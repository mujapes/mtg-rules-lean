#!/usr/bin/env python3
"""Kernel-checked ARM64 staging build with a persistent local artifact cache."""

import argparse
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import fcntl
from graphlib import TopologicalSorter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def signature(path):
    stat = path.stat()
    return [stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns]


def module_graph():
    modules = (ROOT / "gate/modules.txt").read_text().splitlines()
    graph, sources = {}, {}
    for module in modules:
        source = ROOT / (module + ".lean")
        data = source.read_bytes()
        sources[module] = hashlib.sha256(data).hexdigest()
        names = re.findall(rb"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", data, re.M)
        deps = [part.decode().replace(".", "/") for line in names for part in line.split(b"--")[0].split()]
        graph[module] = sorted({dep for dep in deps if dep.startswith("CR/")})
    missing = {dep for deps in graph.values() for dep in deps if dep not in graph}
    if missing:
        raise ValueError("Unregistered local imports: " + ", ".join(sorted(missing)))
    return graph, sources


def tool_identity(lean, old):
    tree = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip()) / "lib/lean"
    files = [lean, *sorted(path for path in tree.rglob("*")
                           if path.is_file() and path.suffix in {".olean", ".so", ".server", ".private"})]
    metadata = [[str(path), signature(path)] for path in files]
    if old.get("metadata") == metadata:
        return old
    signing = hashlib.sha256()
    for path in files:
        signing.update(bytes.fromhex(digest(path)))
    return {"metadata": metadata, "sha256": signing.hexdigest()}


def build(lean, module, source_hash, cache, env):
    target = cache / (module + ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    log = cache / "logs" / (module.replace("/", "_") + ".log")
    source = ROOT / (module + ".lean")
    start = time.monotonic()
    if digest(source) != source_hash:
        log.write_text("Source changed while the dependency graph was running.\n")
        return module, None, 0.0, log
    with tempfile.TemporaryDirectory(prefix=".lean-build-", dir=target.parent) as scratch:
        temporary = Path(scratch) / target.name
        with log.open("wb") as output:
            code = subprocess.run([lean, module + ".lean", "-o", temporary], cwd=ROOT,
                                  env=env, stdout=output, stderr=subprocess.STDOUT).returncode
        elapsed = time.monotonic() - start
        if digest(source) != source_hash:
            with log.open("a") as output:
                output.write("Source changed while Lean was checking the module.\n")
            code = 1
        if code:
            return module, None, elapsed, log
        temporary.replace(target)
        return module, signature(target), elapsed, log


def write_manifest(manifest, tool, modules):
    temporary = manifest.with_name("manifest.next.json")
    with temporary.open("w") as file:
        json.dump({"tool": tool, "modules": modules}, file, separators=(",", ":"))
    temporary.replace(manifest)


def run(args, cache):
    manifest = cache / "manifest.json"
    saved = json.loads(manifest.read_text()) if manifest.exists() else {}
    graph_started = time.monotonic()
    graph, sources = module_graph()
    order = list(TopologicalSorter(graph).static_order())
    tool = tool_identity(args.lean, saved.get("tool", {}))
    prior = saved.get("modules", {})
    env = dict(os.environ, LEAN_PATH=str(cache))
    if args.fork:
        socket = subprocess.check_output([args.fork, "start", args.lean.parent.parent], text=True).strip()
        if not Path(socket).is_socket():
            raise ValueError("Lean fork server did not start")
        env["LEAN_FORK_SOCK"] = socket
    else:
        env.pop("LEAN_FORK_SOCK", None)

    policy = digest(Path(__file__))
    users = defaultdict(list)
    keys = {}
    current = {}
    for module in order:
        for dep in graph[module]:
            users[dep].append(module)
        key = hashlib.sha256(json.dumps([tool["sha256"], policy,
                                         sources[module], [keys[dep] for dep in graph[module]]]).encode()).hexdigest()
        keys[module] = key
        old = prior.get(module, {})
        obj = cache / (module + ".olean")
        if old.get("key") == key and obj.is_file() and old.get("object") == signature(obj):
            current[module] = old
    dirty = set(graph) - current.keys()
    critical = {}
    for module in reversed(order):
        estimate = prior.get(module, {}).get("seconds", 1.0) if module in dirty else 0.0
        critical[module] = estimate + max((critical[user] for user in users[module]), default=0.0)

    sorter = TopologicalSorter(graph)
    sorter.prepare()
    active, ready, timings, failures = {}, [], [], set()
    checkpoint_interval = 15.0
    next_checkpoint = time.monotonic() + checkpoint_interval
    print(f"Planning {len(graph)} modules in {time.monotonic() - graph_started:.2f}s, "
          f"{len(dirty)} to build", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while True:
            for module in sorter.get_ready():
                heapq.heappush(ready, (-critical[module], module))
            while ready and len(active) < args.jobs:
                _, module = heapq.heappop(ready)
                if failures.intersection(graph[module]):
                    failures.add(module)
                    sorter.done(module)
                elif module in current:
                    sorter.done(module)
                else:
                    active[pool.submit(build, args.lean, module, sources[module], cache, env)] = module
            if active:
                completed, _ = wait(active, return_when=FIRST_COMPLETED)
                for future in completed:
                    module, artifact, seconds, log = future.result()
                    active.pop(future)
                    timings.append((seconds, module))
                    if artifact is None:
                        failures.add(module)
                        print(f"FAIL {module} ({seconds:.2f}s): {log}", flush=True)
                    else:
                        current[module] = {"key": keys[module], "object": artifact, "seconds": seconds}
                    sorter.done(module)
                now = time.monotonic()
                if now >= next_checkpoint:
                    write_manifest(manifest, tool, current)
                    print(f"{len(timings)}/{len(dirty)} rebuilds finished, "
                          f"{len(failures)} failed or blocked", flush=True)
                    next_checkpoint = now + checkpoint_interval
            elif not sorter.is_active():
                break

    write_manifest(manifest, tool, current)
    with (cache / "timings.jsonl").open("a") as history:
        history.write(json.dumps({"time": time.time(), "wall": time.monotonic() - graph_started,
                                  "jobs": args.jobs, "fork": args.fork is not None,
                                  "rebuilt": len(timings), "failed_or_blocked": len(failures),
                                  "modules": dict((module, seconds) for seconds, module in timings)}) + "\n")
    for seconds, module in sorted(timings, reverse=True)[:10]:
        print(f"{seconds:7.2f}s {module}")
    print(f"{len(current)}/{len(graph)} passed, {len(failures)} failed or blocked, "
          f"{time.monotonic() - graph_started:.2f}s total")
    return bool(failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path, help="persistent directory outside the source checkout")
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--fork", type=Path, help="optional Lean fork-server launcher")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    args.lean = args.lean.resolve(strict=True)
    args.fork = args.fork.resolve(strict=True) if args.fork else None
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    cache = args.cache.resolve()
    if cache.is_relative_to(ROOT):
        parser.error("cache must be outside the source checkout")
    (cache / "logs").mkdir(parents=True, exist_ok=True)
    with (cache / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run(args, cache)


if __name__ == "__main__":
    raise SystemExit(main())
