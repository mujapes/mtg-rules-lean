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

private def choiceOverride (g : Game) (player : Nat) : List Int → Option Nat
  | [affected, controller, 1] =>
    if affected == (player : Int) && (g.pls[controller.toNat]?).any (fun seat => !seat.lost) then
      some controller.toNat
    else none
  | _ => none

/-- An active grant changes who decides, while the acting seat is preserved. -/
def choiceController (g : Game) (player : Nat) : Nat :=
  ((g.ext tag).findSome? (choiceOverride g player)).getD player

/-- Controlling other seats leaves a player's own decisions with that player
when no grant affects their seat. -/
theorem own_choices_without_grant (g : Game) (player : Nat)
    (unaffected : ∀ controller, [(player : Int), controller, 1] ∉ g.ext tag) :
    choiceController g player = player := by
  have empty : (g.ext tag).findSome? (choiceOverride g player) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro row present
    unfold choiceOverride
    split
    · rename_i original affected controller
      have different : affected ≠ (player : Int) := by
        intro same
        apply unaffected controller
        subst affected
        exact present
      simp [different]
    · rfl
  simp [choiceController, empty]

/-- If the active record grants a player control of their own decisions, the
input boundary accepts that player's decisions in the ordinary way. -/
theorem self_grant (g : Game) (player : Nat) (rows : List (List Int))
    (first : g.ext tag = [Int.ofNat player, Int.ofNat player, 1] :: rows)
    (live : (g.pls[player]?).any (fun seat => !seat.lost) = true) :
    choiceController g player = player := by
  simp [choiceController, first, choiceOverride, live]

theorem later_control_grant_appends (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).ext tag =
      g.ext tag ++ [[Int.ofNat player, Int.ofNat controller, 0]] := by
  simp [controlNextTurn, EffI.run, Ext.put]

theorem control_grant_keeps_objects (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).objs = g.objs := rfl

end CR.PlayerControl
