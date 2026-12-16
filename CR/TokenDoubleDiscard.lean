import CR.ReplGame
import CR.Madness
/-!
# GAP 94 (701.7b): token replacements: on CREATE see printed token values (before continuous
effects); on ENTER see values with continuous effects. Two hooks, two snapshots.
# GAP 95 (701.9c): a cost needing a characteristic of a card discarded face-hidden is unpayable
-> rewind (734). Engine: discarded cards carry `revealed`; cost check requires it.
# GAP 96 (701.10b/11b): "double power" = gain +X/+0 where X = power at resolution, frozen.
Later pumps aren't doubled; negative power doubles to more negative (X < 0).
-/
namespace CR.TokenDoubleDiscard

/-- double: freeze X at resolution, add it as a modifier -/
def doubleNow (p : Int) : Int := p   -- the frozen +X
def finalPower (base : Int) (frozenX : Int) (laterPump : Int) : Int := base + frozenX + laterPump

theorem later_not_doubled : finalPower 2 (doubleNow 2) 3 = 7 := rfl
theorem negative_doubles : finalPower (-1) (doubleNow (-1)) 0 = -2 := rfl

structure Discarded where
  revealed : Bool
  isCreature : Bool

def costOK (d : Discarded) : Bool := d.revealed && d.isCreature

theorem hidden_fails (c : Bool) : costOK ⟨false, c⟩ = false := rfl

inductive Hook | onCreate | onEnter

def sees (h : Hook) (printed withEffects : Nat) : Nat :=
  match h with
  | .onCreate => printed
  | .onEnter => withEffects

theorem create_printed : sees .onCreate 1 3 = 1 := rfl
theorem enter_effects : sees .onEnter 1 3 = 3 := rfl

/-! ## 701.9b: choosing cards to discard -/

open CR.Gm CR.GameValid

inductive DiscardChoice where
  | owner
  | byPlayer (chooser : Nat)
  | random

def handChoices (g : Game) (player : Nat) : List Nat :=
  (g.objs.filter (isZ .hand player)).map (·.p.id)

private def chooseHand : (Nat → Nat) → Nat → Nat → List Nat → List Nat
  | _, _, 0, _ => []
  | _, _, _, [] => []
  | pick, key, count + 1, first :: rest =>
    let hand := first :: rest
    let preferred := pick key
    let id := if hand.contains preferred then preferred else first
    id :: chooseHand pick (key + 1) count (hand.erase id)

def selectedDiscards (g : Game) (player key count : Nat) (choice : DiscardChoice) : List Nat :=
  let hand := (handChoices g player).eraseDups
  match choice with
  | .owner => chooseHand (fun i => g.picks (player, i)) key count hand
  | .byPlayer chooser => chooseHand (fun i => g.picks (chooser, i)) key count hand
  | .random => (hand.mergeSort fun a b => decide (g.rnd a ≤ g.rnd b)).take count

/-- Capture the cards before any moves. Each attempted discard goes through
the ordinary replacement path and still requires the same hand identity. -/
def discardChosen (player key count : Nat) (choice : DiscardChoice := .owner) : EffI :=
  ReplGame.lookL (fun g => selectedDiscards g player key count choice) fun ids =>
    ids.foldr (fun id next =>
      .seq (CR.Mad.discardWithRegisteredMadness player id) next) (.prims 0 [])

theorem discard_default (g : Game) (player key count : Nat) :
    selectedDiscards g player key count .owner = selectedDiscards g player key count (.byPlayer player) :=
  rfl

theorem random_discard_in_hand (g : Game) (player key count id : Nat)
    (chosen : id ∈ selectedDiscards g player key count .random) : id ∈ handChoices g player := by
  unfold selectedDiscards at chosen
  exact List.mem_eraseDups.mp (List.mem_mergeSort.mp (List.mem_of_mem_take chosen))

#guard
  let madnessCard : CR.SB.Perm :=
    { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false,
      legend := false, kwp := [(260, 0)] }
  let ordinaryCard := { madnessCard with id := 2, kwp := [] }
  let player : CR.SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let board : CR.Gm.Game :=
    { objs := [{ zone := .hand, p := madnessCard }, { zone := .hand, p := ordinaryCard }],
      pls := [player, player], fresh := 3 }
  let zero : Cost := ⟨{}, 0, 0, {}⟩
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => zero, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  (CR.Mad.configureMadness rules board 260 (fun _ => zero)).any fun (_, ready) =>
    let competing := { ready with ext := fun tag =>
      if tag = ReplGame.rTag then [[-1, 0, 6, 1, 1, 3, 2, 6, 0, -1, 1]] else ready.ext tag }
    let pick (slot : Nat) :=
      { competing with picks := fun key =>
        if key = (0, ReplGame.rKey + competing.evs.length) then slot else 0 }
    let after := (CR.ReplGame.replT (discardChosen 0 0 2)).run (pick 1)
    let redirected := (ReplGame.replT (discardChosen 0 0 2)).run (pick 0)
    (CR.Gm.objById redirected 3).any (fun o => o.zone == .command) &&
      !redirected.evs.contains (CR.Mad.madnessExiledEvent 3 260 0) &&
      (redirected.ext ReplGame.rTag).isEmpty &&
      after.evs.contains (CR.Mad.madnessExiledEvent 3 260 0) &&
      (CR.Gm.objById after 4).any (fun o => o.zone == .graveyard)

end CR.TokenDoubleDiscard
