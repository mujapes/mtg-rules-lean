import CR.GameStrike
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
deriving instance Inhabited for CR.SB.Pl
namespace CR.FlowSim2
open CR CR.Gm CR.SB

def rnd (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
def table : CR.Table := ⟨2, by decide⟩
def rules {α} : Decl.Rules α := { restrict := fun _ => true, reqs := [] }

def mk (id ctrl : Nat) (z : Zone) (r : Nat) : GO :=
  { zone := z, p := { id := id, ctrl := ctrl, tough := 2, damage := 0, dt := false, legend := false, name := r % 6, creatureOrBattle := true, tapped := r % 3 == 0, kw := (if r % 4 == 0 then 1 else 0) + (if r % 7 == 0 then 2 else 0) + (if r % 5 == 0 then 4 else 0) + (if r % 11 == 0 then 32 else 0) + (if r % 13 == 0 then 64 else 0) + (if r % 9 == 0 then 8 else 0), power := 2 } }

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

/-- default damage assignment: unblocked -> defending player; blocked -> all to its first
remaining blocker; blocker -> its attacker. Always legal without trample choices. -/
def defAsg (x : FX) (dp : Nat) : List (Nat × Tgt × Nat) :=
  let g := gOf x
  let fb := x.fd.fb
  let ds := stepDealers x
  let pw := fun i => ((permOf g i).map (·.power)).getD 0
  (fb.fa.attackers.filter ds.contains).filterMap (fun a =>
    if (blockersFor fb a).isEmpty then some (a, Tgt.pl dp, pw a)
    else match blkList g fb a with
      | [] => none
      | b :: _ => some (a, Tgt.obj b.id, pw a)) ++
  (fb.blocks.filter (fun p => ds.contains p.1 && (permOf g p.1).isSome)).map (fun p => (p.1, Tgt.obj p.2, pw p.1))

def run1 (seed moves rate : Nat) : List String × Nat × Nat := Id.run do
  let (r0, b0) := gen seed
  let mut r := r0
  let mut x : FX := { fd := { fb := b0 } }
  let mut bad : List String := []
  let mut hits := 0
  for _ in [0:moves] do
    r := rnd r
    let fb := x.fd.fb
    let fs := fb.fa.fs
    let dp := 1 - fs.pos.active
    if canDeclare fb.fa then
      let el := eligible fs.ps.s.g fs.pos.active
      let fa' := declare rules fb.fa (pick (r / 3) el)
      if !(fa'.attackers.all el.contains) then bad := bad ++ ["J4 ineligible attacker"]
      x := { x with fd := { x.fd with fb := { fb with fa := fa' } } }
    else if canBlock fb then
      let el := eligibleB fs.ps.s.g dp fb.fa.attackers
      x := { x with fd := { x.fd with fb := declareB rules dp fb (pick (r / 5) el) } }
    else if canDealX x then
      let asg := defAsg x dp
      let lifeBefore := ((gOf x).pls.getD dp default).life
      let x' := dealX dp x asg
      if x'.stage == x.stage then bad := bad ++ ["J7 legal default assignment rejected"]
      let toPl := ((asg.filter fun e => match e.2.1 with | .pl _ => true | _ => false).map (·.2.2)).sum
      if ((gOf x').pls.getD dp default).life != lifeBefore - toPl then bad := bad ++ ["J8 life loss != unblocked damage"]
      if toPl > 0 then hits := hits + 1
      x := x'
    else
      let d : Option (Nat × Nat) := if r / 16 % rate == 0 && fs.ps.s.stack.length < 3 then some (r % 100, 0) else none
      let wasDone := fs.ps.stepDone
      let x' := moveX table (fun _ => []) (fun _ s => s) x d
      let fs' := x'.fd.fb.fa.fs
      if fs'.pos != fs.pos then
        if !wasDone then bad := bad ++ ["J1 step changed early"]
        if !(fs'.ps.holder == fs'.pos.active && fs'.ps.passes == 0) then bad := bad ++ ["J2 priority at step start"]
        if fs'.pos.step == .untap then
          if fs'.ps.s.g.objs.any (fun o => onBf o && o.p.ctrl == fs'.pos.active && o.p.tapped) then bad := bad ++ ["J3 tapped after untap"]
      let newCombat := fs'.pos != fs.pos && fs'.pos.step == .endCombat
      x := if newCombat then { fd := { fb := x'.fd.fb } } else x'
      if fs'.pos.step == .untap then x := { x with fd := { x.fd with fb := { x.fd.fb with blocks := [], declaredB := false } } }
    let is := (gOf x).objs.map (·.p.id)
    if is.eraseDups.length != is.length then bad := bad ++ ["J5 duplicate ids"]
  if x.fd.fb.fa.fs.pos.turn ≤ 1 then bad := bad ++ [s!"J6 stuck in turn 1 at {repr x.fd.fb.fa.fs.pos.step} stage {x.stage} done {x.fd.fb.fa.fs.ps.stepDone} passes {x.fd.fb.fa.fs.ps.passes} stack {x.fd.fb.fa.fs.ps.s.stack.length} atk {x.fd.fb.fa.attackers.length}"]
  return (bad, x.fd.fb.fa.fs.pos.turn, hits)
end CR.FlowSim2

open CR.FlowSim2 in
def main (args : List String) : IO Unit := do
  let games := (args.getD 0 "200").toNat!
  let moves := (args.getD 1 "300").toNat!
  let rate := (args.getD 2 "4").toNat!
  let mut hits := 0
  let mut total := 0
  let mut turns := 0
  let mut kinds : List (String × Nat) := []
  for i in [0:games] do
    let (bad, t, h) := run1 (i * 7919 + 1) moves rate
    hits := hits + h
    turns := turns + t
    total := total + bad.length
    for b in bad do
      kinds := match kinds.find? (·.1 == b) with
        | some _ => kinds.map fun (k, n) => if k == b then (k, n + 1) else (k, n)
        | none => kinds ++ [(b, 1)]
  IO.println s!"games {games} moves {moves} rate 1/{rate} turns-reached {turns} combats-with-player-damage {hits} violations {total}"
  for (k, n) in kinds do IO.println s!"  {n}  {k}"
