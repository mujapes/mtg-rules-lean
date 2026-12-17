import CR.ExtStore

/-! # 724.1: control of a player's decisions during their next turn -/

namespace CR.PlayerControl
open CR.Gm CR.GameValid

def tag : Nat := 168

def scopedTag : Nat := 193

def controlRow (player controller : Nat) (active : Bool) (policy : Option Nat) : List Int :=
  [(player : Int), (controller : Int), if active then 1 else 0] ++ policy.toList.map Int.ofNat

/-- The grant waits for the affected seat's next turn. An optional
policy identifies the restrictions or required actions of this grant. -/
def controlNextTurn (controller player : Nat) (policy : Option Nat := none) : EffI :=
  .book (fun g => Ext.put g tag (controlRow player controller false policy))
    (Ext.put_book tag (fun _ => controlRow player controller false policy))

private def pending : List Int → Option (Nat × Nat × Option Nat)
  | [player, controller, 0] => some (player.toNat, controller.toNat, none)
  | [player, controller, 0, policy] => some (player.toNat, controller.toNat, some policy.toNat)
  | _ => none

/-- A skipped turn expires the previous active grant and leaves pending
grants in their original order for the next turn actually taken. -/
def waitControl (g : Game) : List (List Int) := (g.ext tag).filter fun row => (pending row).isSome

theorem waitControl_preserves_pending (g : Game) (player controller : Nat) (policy : Option Nat) :
    controlRow player controller false policy ∈ waitControl g ↔
      controlRow player controller false policy ∈ g.ext tag := by
  cases policy <;> simp [waitControl, controlRow, pending]

/-- At a turn boundary expire the old controller, activate the last grant
for each seat taking the turn, and keep grants for later turns. -/
def advanceControl (g : Game) (active : Nat) : List (List Int) :=
  let queue := (g.ext tag).filterMap pending
  let seats := (List.range g.pls.length).filter (seatAllowed g active)
  let waiting := (queue.filter fun (player, _, _) => !seats.contains player).map
    (fun (player, controller, policy) => controlRow player controller false policy)
  waiting ++ seats.filterMap fun player =>
    ((queue.reverse.find? (·.1 == player)).map fun (_, controller, policy) =>
      controlRow player controller true policy)

private def activeGrant (g : Game) (player : Nat) : List Int → Option (Nat × Option Nat)
  | affected :: controller :: 1 :: rest =>
    if affected == (player : Int) && (g.pls[controller.toNat]?).any (fun seat => !seat.lost) then
      match rest with
      | [] => some (controller.toNat, none)
      | [policy] => some (controller.toNat, some policy.toNat)
      | _ => none
    else none
  | _ => none

private def activeRows (g : Game) : List (List Int) :=
  (g.ext scopedTag).reverse ++ g.ext tag

private def popScopedGrant (g : Game) : Game :=
  { g with ext := fun key =>
      if key = scopedTag then (g.ext scopedTag).reverse.tail.reverse else g.ext key }

/-- A limited-duration grant applies while its enclosed effect
resolves. Nested grants restore the enclosing grant as each ends. -/
def withScopedControl (controller player : Nat) (policy : Option Nat) (effect : EffI) : EffI :=
  let row := controlRow player controller true policy
  .seq (.book (fun g => Ext.put g scopedTag row) (Ext.put_book scopedTag (fun _ => row)))
    (.seq effect (.book popScopedGrant (fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))

/-- An active grant changes who decides, while the acting seat is preserved. -/
def choiceController (g : Game) (player : Nat) : Nat :=
  (((activeRows g).findSome? (activeGrant g player)).map Prod.fst).getD player

/-- Use the same active grant for both the decision maker and the
restrictions. A later grant without a policy supersedes the old one. -/
def choicePolicy (g : Game) (player : Nat) : Option Nat :=
  ((activeRows g).findSome? (activeGrant g player)).bind fun (controller, policy) =>
    if controller == player then none else policy

/-- The selected option is supplied by the current decision maker.
The branches still describe the affected player's choices and resources. -/
def chooseControlled (player key : Nat) (impossible : Bool) (fallback count : Nat)
    (legal : Game → Nat → Bool) (branches : Nat → EffI) : EffI :=
  .look (fun g => pickC g (choiceController g player) key impossible fallback count legal) branches

/-- Controlling other seats leaves a player's own decisions with that player
when no grant affects their seat. -/
theorem own_choices_without_grant (g : Game) (player : Nat)
    (unaffected : ∀ controller rest, (Int.ofNat player :: controller :: 1 :: rest) ∉ activeRows g) :
    choiceController g player = player := by
  have empty : (activeRows g).findSome? (activeGrant g player) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro row present
    unfold activeGrant
    split
    · rename_i original affected controller rest
      have different : affected ≠ (player : Int) := by
        intro same
        apply unaffected controller rest
        subst affected
        exact present
      simp [different]
    · rfl
  simp [choiceController, empty]

/-- If the active record grants a player control of their own decisions, the
input boundary accepts that player's decisions in the ordinary way. -/
theorem self_grant (g : Game) (player : Nat) (rows : List (List Int))
    (first : g.ext tag = [Int.ofNat player, Int.ofNat player, 1] :: rows)
    (unscoped : g.ext scopedTag = []) (live : (g.pls[player]?).any (fun seat => !seat.lost) = true) :
    choiceController g player = player := by
  simp [choiceController, activeRows, first, unscoped, activeGrant, live]

theorem later_control_grant_appends (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).ext tag =
      g.ext tag ++ [[Int.ofNat player, Int.ofNat controller, 0]] := by
  simp [controlNextTurn, controlRow, EffI.run, Ext.put]

theorem control_grant_keeps_objects (g : Game) (controller player : Nat) :
    ((controlNextTurn controller player).run g).objs = g.objs := rfl

/-- The optional policy follows its own grant through the turn
boundary. A later grant of control can remove that earlier restriction. -/
theorem restriction_follows_grant :
    let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game : Game := { objs := [], fresh := 0, pls := [seat, seat] }
    let queued := (controlNextTurn 1 0 (some 7)).run game
    let startTurn (g : Game) : Game :=
      { g with ext := fun key => if key = tag then advanceControl g 0 else g.ext key }
    let start := startTurn queued
    let replacement := startTurn ((controlNextTurn 1 0).run queued)
    choiceController start 0 = 1 ∧ choicePolicy start 0 = some 7 ∧
      choiceController replacement 0 = 1 ∧ choicePolicy replacement 0 = none := by
  decide

/-- A choice inside the scoped effect uses the controlling player's
selection, and the affected player's choices are their own again afterward. -/
theorem scoped_control_chooses_and_restores :
    let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game : Game := { objs := [], fresh := 0, pls := [seat, seat], picks := fun query => query.1 }
    let effect := chooseControlled 0 0 false 0 2 (fun _ _ => true) fun option =>
      .book (fun g => Ext.emit g 0 [option]) (Ext.emit_book 0 (fun _ => [option]))
    let after := (withScopedControl 1 0 none effect).run game
    after.evs = [.ext 0 [1]] ∧ choiceController after 0 = 0 ∧ after.ext scopedTag = [] := by
  decide

end CR.PlayerControl
