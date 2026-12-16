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

private theorem discardSequence_run (pl : Nat) (ids : List Nat) (g : CR.Gm.Game) :
    (ReplGame.replT (ids.foldr (fun id next =>
      EffI.seq (CR.Mad.discardWithRegisteredMadness pl id) next) (.prims 0 []))).run g =
    ids.foldl (fun state id =>
      (ReplGame.replT (CR.Mad.discardWithRegisteredMadness pl id)).run state) g := by
  induction ids generalizing g with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.foldr_cons, List.foldl_cons, ReplGame.replT, EffI.run]
    exact ih _

/-- The replacement pass reads the chosen identities once and resolves the
discards in that order against the state produced by each prior discard. -/
theorem repl_discardChosen_run (g : CR.Gm.Game) (pl key count : Nat) (choice : DiscardChoice) :
    (ReplGame.replT (discardChosen pl key count choice)).run g =
      (selectedDiscards g pl key count choice).foldl (fun state id =>
        (ReplGame.replT (CR.Mad.discardWithRegisteredMadness pl id)).run state) g := by
  rw [discardChosen, ReplGame.replT_lookL, ReplGame.lookL_run]
  exact discardSequence_run _ _ _

theorem discard_default (g : Game) (player key count : Nat) :
    selectedDiscards g player key count .owner = selectedDiscards g player key count (.byPlayer player) :=
  rfl

private theorem eraseDupsLoop_unique (ids seen : List Nat) (unique : seen.Nodup) :
    (List.eraseDupsBy.loop (· == ·) ids seen).Nodup := by
  induction ids generalizing seen with
  | nil =>
    rw [List.eraseDupsBy.loop]
    exact List.pairwise_reverse.mpr (unique.imp (fun different => Ne.symm different))
  | cons id ids ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih seen unique
    · rename_i missing
      apply ih
      refine List.nodup_cons.mpr ⟨?_, unique⟩
      intro present
      exact List.any_eq_false.mp missing id present (by simp)

private theorem chooseHand_spec (pick : Nat → Nat) (key count : Nat) (hand : List Nat)
    (unique : hand.Nodup) :
    (chooseHand pick key count hand) ⊆ hand ∧
      (chooseHand pick key count hand).Nodup ∧
      (chooseHand pick key count hand).length = min count hand.length := by
  induction count generalizing key hand with
  | zero => simp [chooseHand]
  | succ count ih =>
    cases hand with
    | nil => simp [chooseHand]
    | cons first rest =>
      let hand := first :: rest
      let id := if hand.contains (pick key) then pick key else first
      have present : id ∈ hand := by
        dsimp only [id]
        split
        · rename_i chosen
          simpa using chosen
        · exact List.mem_cons_self ..
      obtain ⟨subset, nodup, size⟩ := ih (key + 1) (hand.erase id) (unique.erase id)
      change (id :: chooseHand pick (key + 1) count (hand.erase id)) ⊆ hand ∧ _
      refine ⟨?_, List.nodup_cons.mpr ⟨fun duplicate => unique.not_mem_erase (subset duplicate), nodup⟩, ?_⟩
      · intro a found
        rcases List.mem_cons.mp found with rfl | later
        · exact present
        · exact List.erase_subset (subset later)
      · change (id :: chooseHand pick (key + 1) count (hand.erase id)).length = _
        rw [List.length_cons, size, List.length_erase_of_mem present]
        simp only [hand, List.length_cons]
        omega

/-- Every choice policy produces distinct cards from the current hand.
If fewer cards are available than requested, it selects the whole hand. -/
theorem selectedDiscards_spec (g : Game) (player key count : Nat) (choice : DiscardChoice) :
    selectedDiscards g player key count choice ⊆ handChoices g player ∧
      (selectedDiscards g player key count choice).Nodup ∧
      (selectedDiscards g player key count choice).length =
        min count (handChoices g player).eraseDups.length := by
  let hand := (handChoices g player).eraseDups
  have unique : hand.Nodup := eraseDupsLoop_unique _ [] List.nodup_nil
  have withChoice (pick : Nat → Nat) : chooseHand pick key count hand ⊆ handChoices g player ∧
      (chooseHand pick key count hand).Nodup ∧
      (chooseHand pick key count hand).length = min count hand.length := by
    obtain ⟨subset, nodup, size⟩ := chooseHand_spec pick key count hand unique
    exact ⟨fun _ h => List.mem_eraseDups.mp (subset h), nodup, size⟩
  cases choice with
  | owner => exact withChoice _
  | byPlayer chooser => exact withChoice _
  | random =>
    let sorted := hand.mergeSort (fun a b => decide (g.rnd a ≤ g.rnd b))
    have perm : sorted.Perm hand := List.mergeSort_perm _ _
    have nodup : sorted.Nodup := perm.nodup_iff.mpr unique
    refine ⟨fun _ h => List.mem_eraseDups.mp (perm.mem_iff.mp (List.mem_of_mem_take h)), ?_, ?_⟩
    · exact List.Pairwise.take nodup
    · change (sorted.take count).length = min count hand.length
      rw [List.length_take, perm.length_eq]

/-- A specified chooser's submitted card is taken first when it is in the
affected player's hand and at least one discard was requested. -/
theorem selectedDiscard_first_choice (g : Game) (pl chooser key count : Nat)
    (available : g.picks (chooser, key) ∈ handChoices g pl) :
    (selectedDiscards g pl key (count + 1) (.byPlayer chooser)).head? =
      some (g.picks (chooser, key)) := by
  have member : g.picks (chooser, key) ∈ (handChoices g pl).eraseDups :=
    List.mem_eraseDups.mpr available
  unfold selectedDiscards
  cases hand : (handChoices g pl).eraseDups with
  | nil => simp [hand] at member
  | cons first rest =>
    simp only [hand] at member
    have contains : (first :: rest).contains (g.picks (chooser, key)) = true := by simpa using member
    simp only [hand, chooseHand, contains, ite_true, List.head?_cons]

theorem random_discard_in_hand (g : Game) (player key count id : Nat)
    (chosen : id ∈ selectedDiscards g player key count .random) : id ∈ handChoices g player :=
  (selectedDiscards_spec g player key count .random).1 chosen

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
