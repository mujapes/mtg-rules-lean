import CR.GameBlock
/-!
# Random games on the whole turn flow (12-05): FS/FA/FB = steps + priority + declarations.
Players pass or put a dummy object on the stack; attackers/blockers are random legal subsets.
Checks (not yet proved as invariants):
  J1 the step changes only when the step was done (500.2)
  J2 at the start of every step the active player holds priority with 0 passes (117.3a)
  J3 in the untap step no permanent of the active player is tapped (502.3)
  J4 every declared attacker was eligible at declaration (untapped, own, not sick unless haste)
  J5 object ids unique; J6 turns keep advancing (liveness: turn > 1 reached)
Run: LEAN_PATH=<lean>/lib/lean:.. lean --run sim/Flow.lean [games] [moves]
-/
namespace CR.FlowSim
open CR CR.Gm CR.SB

def rnd (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
def table : CR.Table := ⟨2, by decide⟩
def rules {α} : Decl.Rules α := { restrict := fun _ => true, reqs := [] }

def mk (id ctrl : Nat) (z : Zone) (r : Nat) : GO :=
  { zone := z, p := { id := id, ctrl := ctrl, tough := 2, damage := 0, dt := false, legend := false, name := r % 6, creatureOrBattle := true, tapped := r % 3 == 0, kw := (if r % 4 == 0 then 1 else 0) + (if r % 7 == 0 then 2 else 0) + (if r % 5 == 0 then 4 else 0), power := 2 } }

def gen (seed : Nat) : Nat × FB := Id.run do
  let mut r := seed
  let mut objs : List GO := []
  let mut id := 0
  for pl in [0, 1] do
    for z in [Zone.battlefield, .battlefield, .battlefield, .library, .library, .library, .library] do
      r := rnd r; objs := objs ++ [mk id pl z (r / 7)]; id := id + 1
  let p0 : Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := objs, fresh := id, pls := [p0, p0] }
  let fs : FS := { pos := { turn := 1, active := 0, step := .upkeep },
                   ps := { s := { g := g }, active := 0, holder := 0, passes := 0 } }
  return (r, { fa := { fs := fs } })

def pick {α} (r : Nat) (l : List α) : List α := (l.zipIdx.filter fun (_, i) => (r >>> i) % 2 == 1).map (·.1)

def run1 (seed moves : Nat) : List String × Nat := Id.run do
  let (r0, b0) := gen seed
  let mut r := r0
  let mut fb := b0
  let mut bad : List String := []
  for _ in [0:moves] do
    r := rnd r
    let fs := fb.fa.fs
    -- turn-based declarations first
    if canDeclare fb.fa then
      let el := eligible fs.ps.s.g fs.pos.active
      let A := pick (r / 3) el
      let fa' := declare rules fb.fa A
      if !(fa'.attackers.all el.contains) then bad := bad ++ ["J4 ineligible attacker"]
      fb := { fb with fa := fa' }
    else if canBlock fb then
      let el := eligibleB fs.ps.s.g (1 - fs.pos.active) fb.fa.attackers
      fb := declareB rules (1 - fs.pos.active) fb (pick (r / 5) el)
    else
      let d : Option (Nat × Nat) := if r / 16 % 4 == 0 && fs.ps.s.stack.length < 3 then some (r % 100, 0) else none
      let wasDone := fs.ps.stepDone
      let fa' := moveA table (fun _ => []) (fun _ s => s) fb.fa d
      let fs' := fa'.fs
      if fs'.pos != fs.pos then
        if !wasDone then bad := bad ++ ["J1 step changed early"]
        if !(fs'.ps.holder == fs'.pos.active && fs'.ps.passes == 0) then bad := bad ++ ["J2 priority at step start"]
        if fs'.pos.step == .untap then
          if fs'.ps.s.g.objs.any (fun o => onBf o && o.p.ctrl == fs'.pos.active && o.p.tapped) then bad := bad ++ ["J3 tapped after untap"]
      fb := { fa := fa', blocks := if fs'.pos.step == .untap then [] else fb.blocks }
    let is := fb.fa.fs.ps.s.g.objs.map (·.p.id)
    if is.eraseDups.length != is.length then bad := bad ++ ["J5 duplicate ids"]
  if fb.fa.fs.pos.turn ≤ 1 then bad := bad ++ ["J6 stuck in turn 1"]
  return (bad, fb.fa.fs.pos.turn)

end CR.FlowSim

open CR.FlowSim in
def main (args : List String) : IO Unit := do
  let games := (args.getD 0 "200").toNat!
  let moves := (args.getD 1 "300").toNat!
  let mut total := 0
  let mut turns := 0
  let mut kinds : List (String × Nat) := []
  for i in [0:games] do
    let (bad, t) := run1 (i * 7919 + 1) moves
    turns := turns + t
    total := total + bad.length
    for b in bad do
      kinds := match kinds.find? (·.1 == b) with
        | some _ => kinds.map fun (k, n) => if k == b then (k, n + 1) else (k, n)
        | none => kinds ++ [(b, 1)]
  IO.println s!"games {games} moves {moves} turns-reached {turns} violations {total}"
  for (k, n) in kinds do IO.println s!"  {n}  {k}"
