import CR.DeclGate

open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

private def player : SB.Pl :=
  { life := 20, poison := 0, drewEmpty := false, lost := false }

private def creature (id controller : Nat) : GO :=
  { owner := controller, zone := .battlefield
    p := { id, ctrl := controller, name := id, power := 3, tough := 3, damage := 0
           dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }

private def board (extraBlockers : Nat) : FC :=
  let extras := (List.range extraBlockers).map (fun index => creature (20 + index) 2)
  let game : Game :=
    { objs := [creature 5 0, creature 7 0, creature 9 1, creature 11 2] ++ extras
      pls := [player, player, player]
      fresh := 20 + extraBlockers
      tbase := fun _ => ⟨2 ^ SB.CT.creature, true, []⟩ }
  { pos := ⟨1, 0, .blockers⟩
    cc := { atk := [5, 7], dfd := fun id => if id == 5 then .pl 1 else .pl 2
            c := { ps := { s := { g := game }, active := 0, holder := 0, passes := 0 }
                   pools := [{}, {}, {}] } } }

private def rules : DeclGate.DRules :=
  { bReqs := fun _ => [fun blocks => blocks.contains (9, 5)] }

private def submission : List (Nat × DeclGate.BDecl) := [(1, [])]

@[noinline] private def previousCompletion (state : FC) : Bool :=
  (DeclGate.blkCands state).any fun combined =>
    submission.all (fun group => (DeclGate.blocksForDefender state group.1 combined).isPerm group.2) &&
      blockProposalOK state.cc combined && DeclGate.gate rules state (.block combined)

@[noinline] private def currentCompletion (state : FC) : Bool :=
  DeclGate.hasBlockCompletion rules state submission

private def measureCompletion (run : FC → Bool) (state : FC) : IO Nat := do
  let start ← IO.monoNanosNow
  if run state then
    throw (IO.userError "Accepted a submission that omits a required block")
  let finish ← IO.monoNanosNow
  pure (finish - start)

/-- Compare the two completion checks as the second defender's board grows.
Run against the incremental gate cache using Lean with the `--run` option. -/
def main : IO Unit := do
  IO.println "extra_blockers\tprevious_ns\tcurrent_ns"
  for size in [0, 1, 2] do
    let state := board size
    let previous ← measureCompletion previousCompletion state
    let current ← measureCompletion currentCompletion state
    IO.println s!"{size}\t{previous}\t{current}"
