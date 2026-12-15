import CR.ExtStore

/-! # 724.1: control of a player's decisions during their next turn -/

namespace CR.PlayerControl
open CR.Gm CR.GameValid

def tag : Nat := 168

/-- The grant waits for the affected seat's next turn. -/
def controlNextTurn (controller player : Nat) : EffI :=
  .book (fun g => Ext.put g tag [player, controller, 0]) (Ext.put_book tag (fun _ => [player, controller, 0]))

private def pending : List Int → Option (Nat × Nat)
  | [player, controller, 0] => some (player.toNat, controller.toNat)
  | _ => none

/-- At a turn boundary expire the old controller, activate the last grant
for each seat taking the turn, and keep grants for later turns. -/
def advanceControl (g : Game) (active : Nat) : List (List Int) :=
  let queue := (g.ext tag).filterMap pending
  let seats := (List.range g.pls.length).filter (seatAllowed g active)
  let waiting := (queue.filter fun (player, _) => !seats.contains player).map
    (fun (player, controller) => [Int.ofNat player, Int.ofNat controller, 0])
  waiting ++ seats.filterMap fun player =>
    ((queue.reverse.find? (·.1 == player)).map fun (_, controller) =>
      [Int.ofNat player, Int.ofNat controller, 1])

/-- An active grant changes who decides, while the acting seat is preserved. -/
def choiceController (g : Game) (player : Nat) : Nat :=
  ((g.ext tag).findSome? fun
    | [affected, controller, 1] =>
      if affected == (player : Int) && (g.pls[controller.toNat]?).any (fun seat => !seat.lost) then
        some controller.toNat
      else none
    | _ => none).getD player

theorem later_control_grant_appends (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).ext tag =
      g.ext tag ++ [[Int.ofNat player, Int.ofNat controller, 0]] := by
  simp [controlNextTurn, EffI.run, Ext.put]

theorem control_grant_keeps_objects (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).objs = g.objs := rfl

end CR.PlayerControl
