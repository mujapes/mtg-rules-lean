import CR.ExtStore

/-! # 724.1: control of a player's decisions during their next turn -/

namespace CR.PlayerControl
open CR.Gm CR.GameValid

def tag : Nat := 168

def scopedTag : Nat := 193

def controlRow (player controller : Nat) (active : Bool) (policy : Option Nat) : List Int :=
  [(player : Int), (controller : Int), if active then 1 else 0] ++ policy.toList.map Int.ofNat

/-- Shared turns turn a grant to one affected seat into a grant to
each live member of that seat's team. -/
def controlSeats (g : Game) (controller player : Nat) : List Nat :=
  player :: if controller == player then []
    else (List.range g.pls.length).filter (fun seat => seat != player && seatAllowed g player seat)

def grantControlRows (key controller player : Nat) (active : Bool) (policy : Option Nat) (g : Game) : Game :=
  let rows := (controlSeats g controller player).map fun seat => controlRow seat controller active policy
  { g with ext := fun t => if t = key then g.ext t ++ rows else g.ext t }

private theorem grantControlRows_book (key controller player : Nat) (active : Bool) (policy : Option Nat) :
    BookOnly (grantControlRows key controller player active policy) :=
  fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- The grant waits for the affected seat or team's next turn. -/
def controlNextTurn (controller player : Nat) (policy : Option Nat := none) : EffI :=
  .book (grantControlRows tag controller player false policy)
    (grantControlRows_book tag controller player false policy)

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

private def restoreScopedGrants (saved : Nat) (g : Game) : Game :=
  { g with ext := fun key => if key = scopedTag then (g.ext scopedTag).take saved else g.ext key }

/-- A limited-duration grant applies while its enclosed effect
resolves. Nested grants restore the enclosing grants as each ends. -/
def withScopedControl (controller player : Nat) (policy : Option Nat) (effect : EffI) : EffI :=
  .look (fun g => (g.ext scopedTag).length) fun saved =>
    .seq (.book (grantControlRows scopedTag controller player true policy)
      (grantControlRows_book scopedTag controller player true policy))
      (.seq effect (.book (restoreScopedGrants saved) (fun g => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))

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

/-- Read each decision from the decision maker at the time that part
of the effect resolves. The original branches still act for the affected seat. -/
def routeChoices : EffI → EffI
  | .choose player key optional fallback count feasible next =>
    chooseControlled player key optional fallback count feasible (fun i => routeChoices (next i))
  | .seq left right => .seq (routeChoices left) (routeChoices right)
  | .under effect player => .under (routeChoices effect) player
  | .bind effect next => .bind (routeChoices effect) (fun i => routeChoices (next i))
  | .look read next => .look read (fun i => routeChoices (next i))
  | .lookToken read next => .lookToken read (fun profile => routeChoices (next profile))
  | effect => effect

theorem routeChoices_resolves (g : Game) (player key : Nat) (optional : Bool) (fallback count : Nat)
    (feasible : Game → Nat → Bool) (next : Nat → EffI) :
    (routeChoices (.choose player key optional fallback count feasible next)).run g =
      (routeChoices (next (pickC g (choiceController g player) key optional fallback count feasible))).run g := rfl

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
      g.ext tag ++ (controlSeats g controller player).map (fun seat => controlRow seat controller false none) := by
  simp [controlNextTurn, grantControlRows, EffI.run]

theorem next_turn_team_grant (g : Game) (controller player seat : Nat) (policy : Option Nat)
    (other : controller ≠ player) (seated : seat < g.pls.length) (teammate : seatAllowed g player seat = true) :
    controlRow seat controller false policy ∈ ((controlNextTurn controller player policy).run g).ext tag := by
  have member : seat ∈ controlSeats g controller player := by
    unfold controlSeats
    by_cases same : seat = player <;> simp [same, other, seated, teammate]
  simp only [controlNextTurn, EffI.run, grantControlRows, ite_true]
  exact List.mem_append_right _ (List.mem_map_of_mem member)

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

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let game : Game :=
    { objs := [], fresh := 0, pls := List.replicate 4 seat,
      team := some (· / 2), sharedTurnOption := true, picks := fun query => query.1 }
  let pending := (controlNextTurn 2 0 (some 7)).run game
  let started := { pending with ext := fun key => if key = tag then advanceControl pending 0 else pending.ext key }
  let choose := chooseControlled 1 0 false 0 4 (fun _ _ => true) fun option =>
    .book (fun g => Ext.emit g 0 [option]) (Ext.emit_book 0 (fun _ => [option]))
  let selfQueued := (controlNextTurn 0 0).run game
  let selfStarted := { selfQueued with ext := fun key => if key = tag then advanceControl selfQueued 0 else selfQueued.ext key }
  let controlled := (withScopedControl 2 0 none
    (.seq (withScopedControl 3 1 none choose) choose)).run game
  choiceController started 0 == 2 && choiceController started 1 == 2 &&
    choicePolicy started 1 == some 7 && choiceController started 3 == 3 &&
    choiceController selfStarted 1 == 1 &&
    controlled.evs == [.ext 0 [3], .ext 0 [2]] &&
    choiceController controlled 0 == 0 && choiceController controlled 1 == 1 &&
    controlled.ext scopedTag == []

end CR.PlayerControl
