import CR.EnterAttacking

open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

private def player : SB.Pl :=
  { life := 20, poison := 0, drewEmpty := false, lost := false }

private def creature : GO :=
  { owner := 0, zone := .battlefield
    p := { id := 5, ctrl := 0, name := 5, power := 3, tough := 3, damage := 0
           dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }

@[noinline] private def attackersAfterJoin (count defender : Nat) : List Nat :=
  let g : Game := {
    objs := [creature], pls := [player, player, player], fresh := 20
    joinAtk := List.replicate count (5, 0, defender) }
  let combat : CC := { c := { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [{}, {}, {}] } }
  (absorb combat).atk

/-- Time repeated requests for one entrant as the number of requests grows.
Run against the incremental gate cache with Lean's `--run` option. -/
def main : IO Unit := do
  for size in [8, 16, 32, 64, 128, 256] do
    let start ← IO.monoNanosNow
    let mut correct := true
    for i in List.range 4 do
      correct := correct && attackersAfterJoin size (i % 2 + 1) == [5]
    let finish ← IO.monoNanosNow
    unless correct do throw (IO.userError "Repeated join did not add exactly one attacker")
    IO.println s!"{size}\t{finish - start}"
