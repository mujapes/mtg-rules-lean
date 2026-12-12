import CR.KwConvokeLoop
/-!
# 702.180a/b harmonize's "tapping up to one untapped creature you control" on the loop's castC (R37, GAPS 346 (c)) — a LEAF

Harmonize: "You may cast this card from your graveyard by paying [cost] and tapping up to one untapped
creature you control rather than paying this spell's mana cost" and "If you cast this spell using its
harmonize ability, its total cost is reduced by an amount of generic mana equal to the tapped creature's
power." The graveyard permission and the exile-instead part are R35's (Rules.gyc, CR/KwGraveCast). Here:
* the choice (702.180b: chosen with the harmonize cost) is an input row in Game.ext tag 14
  [spell id (g.fresh at the cast), caster, creature id] (as convoke's tag 5)
* `hmRed hj` = Rules.credA: the reduction, only when the alternative cost chosen is the card's harmonize
  cost (card data hj nm = some j), equal to the chosen creature's power if it can be tapped
  (an untapped creature the caster controls on the battlefield)
* `hmX hj` = Rules.xcast: the cast cost part taps that creature as the cast goes through (castMark has
  recorded the alternative cost for the spell id g.fresh in Game.altp before xcast runs, so the tap
  happens only for a harmonize cast)
Theorems: red_harmonize, red_other_alt (no reduction for any other cost or for the mana cost), tapped
(the chosen creature is tapped), not_harmonize_no_tap, at_most_one (at most one creature: only the one
id of the row is tapped), hm_kept (Kept: every loop invariant holds by the once-for-all proof).
OWN CALL HOLES R37-3: "power" is the permanent's power field (SB.Perm.power) on the board the cast reads.
-/
namespace CR.KwHarmonizeTap
open CR CR.Gm CR.GameValid CR.GameValidAll CR.Ext CR.KwConvokeLoop

def hmTag : Nat := 88   -- R8: was 14 (collided with the 104.4c draw record EffWinLose.drawTag)

/-- the creature chosen to tap for the spell about to get id g.fresh -/
def hmChosen (g : Game) : Option Nat :=
  ((get g hmTag).find? fun r => r.head? == some (g.fresh : Int)).bind fun r => (r.drop 2).head?.map Int.toNat

/-- the caster recorded in the row -/
def hmCaster (g : Game) : Nat :=
  (((get g hmTag).find? fun r => r.head? == some (g.fresh : Int)).bind fun r => (r.drop 1).head?).map Int.toNat |>.getD 0

/-- the power of the chosen creature if it can be tapped by pl, else 0 -/
def chosenPow (g : Game) (pl : Nat) : Nat :=
  match hmChosen g with
  | some i => match g.objs.find? (fun o => o.p.id == i && canConvoke pl o) with
    | some o => o.p.power
    | none => 0
  | none => 0

/-- Rules.credA: 702.180a the reduction, only for the harmonize alternative cost -/
def hmRed (hj : Nat → Option Nat) (g : Game) (pl nm : Nat) (alt : Option Nat) : Nat :=
  match hj nm with
  | some j => if alt = some j then chosenPow g pl else 0
  | none => 0

/-- the spell about to get id g.fresh is being cast with alternative cost j (castMark's record) -/
def castWith (g : Game) (j : Nat) : Bool := g.altp.any (· == (g.fresh, j))

/-- Rules.xcast: 702.180b tap the chosen creature as the cost is paid, only for a harmonize cast -/
def hmX (hj : Nat → Option Nat) : XCast where
  h := fun g nm o =>
    match hj nm with
    | some j => if castWith g j && hmChosen g == some o.p.id && canConvoke (hmCaster g) o
        then { o with p := { o.p with tapped := true } } else o
    | none => o
  hh := by
    intro g nm o; simp only []
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- THEOREM (702.180a): cast for its harmonize cost, the total cost is reduced by the chosen creature's power -/
theorem red_harmonize (hj) (g : Game) (pl nm j : Nat) (h : hj nm = some j) :
    hmRed hj g pl nm (some j) = chosenPow g pl := by
  simp [hmRed, h]

/-- THEOREM (702.180a): cast any other way (another alternative cost, or the mana cost) there is no such reduction -/
theorem red_other_alt (hj) (g : Game) (pl nm : Nat) (alt : Option Nat) (h : ∀ j, hj nm = some j → alt ≠ some j) :
    hmRed hj g pl nm alt = 0 := by
  unfold hmRed; split
  · rename_i j hj'; rw [if_neg (h j hj')]
  · rfl

/-- THEOREM (702.180b): in a harmonize cast, the chosen untapped creature the caster controls is tapped -/
theorem tapped (hj) (g : Game) (nm j : Nat) (o : GO) (h : hj nm = some j) (hc : castWith g j = true)
    (hi : hmChosen g = some o.p.id) (hk : canConvoke (hmCaster g) o = true) :
    ((hmX hj).h g nm o).p.tapped = true := by
  simp only [hmX, h]; rw [if_pos (by simp [hc, hi, hk])]

/-- THEOREM: not cast with the harmonize cost (or no harmonize): nothing is tapped by this part -/
theorem not_harmonize_no_tap (hj) (g : Game) (nm : Nat) (o : GO)
    (h : ∀ j, hj nm = some j → castWith g j = false) : (hmX hj).h g nm o = o := by
  simp only [hmX]; split
  · rename_i j hj'; rw [if_neg (by simp [h j hj'])]
  · rfl

/-- THEOREM (702.180a "up to one"): only the one creature named by the row can be tapped -/
theorem at_most_one (hj) (g : Game) (nm : Nat) (o : GO) (hi : hmChosen g ≠ some o.p.id) : (hmX hj).h g nm o = o := by
  simp only [hmX]; split
  · rw [if_neg (by simp [hi])]
  · rfl

/-- THEOREM: the part changes no identity, zone, token flag, owner or controller (every invariant holds) -/
theorem hm_kept (hj) (g : Game) (nm : Nat) : Kept ((hmX hj).h g nm) := (hmX hj).hh g nm

end CR.KwHarmonizeTap
