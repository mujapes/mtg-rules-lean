import CR.CastSacCost
/-!
# Cost keywords on the cast cost parts (R33 breadth, LEAF on Rules.xsac / Rules.xret / XCast / Rules.cred)

* 702.119b emerge from [quality], 702.119c: the sacrificed permanent is chosen as the cost is chosen
  (601.2b) and must have the quality; same slot as emerge (Rules.xsac).
* 702.48a/702.48b offering: sacrifice a permanent of the stated quality as you cast; the cost is
  reduced by its mana cost (Rules.cred).
* 702.180a/702.180b harmonize: tap one untapped creature you control (XCast, an in-place change);
  the cost is reduced by its power (Rules.cred).
* 702.126b improvise is neither an additional nor an alternative cost: it applies only after the
  total cost is locked in (it pays generic mana of the total, never changes it).
* 702.82a/702.82c devour [quality] N: as it enters, sacrifice any number of [quality] creatures;
  it enters with N +1/+1 counters per creature (the entry counters, Game.entP1).
-/
namespace CR.CastCostVariants
open CR CR.Gm CR.GameValid CR.CastSacCost

/-- 702.119b/702.48a: exactly one permanent the caster controls, with the quality -/
def oneWith (q : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) : Bool :=
  match ids with
  | [i] => (findBf g i).any (fun o => o.p.ctrl == pl && q o)
  | _ => false

theorem oneWith_one (q g pl ids) (h : oneWith q g pl ids = true) : ids.length = 1 := by
  unfold oneWith at h; split at h
  · rfl
  · cases h

/-- 702.119c / 601.2b: the choice is recorded with the cost choice and read back for that spell -/
theorem chosen_read (g : Game) (ids : List Nat) (h : (Ext.get g xsTag).find? (fun r => r.head? == some (g.fresh : Int)) = none) :
    xsacExt (choose g ids) g.fresh = ids := choose_read g ids h

/-- 702.48a offering / 702.180a harmonize: the reduction is a number read from the chosen permanent -/
def reduceBy (f : GO → Nat) (g : Game) (ids : List Nat) : Nat :=
  match ids with
  | [i] => ((findBf g i).map f).getD 0
  | _ => 0

theorem reduce_none (f g) : reduceBy f g [] = 0 := rfl

/-- 702.126b: improvise pays part of the generic total; the total itself is unchanged -/
def improvisePay (total tapped : Nat) : Nat × Nat := (total, total - min total tapped)

theorem improvise_total (t k : Nat) : (improvisePay t k).1 = t := rfl
theorem improvise_le (t k : Nat) : (improvisePay t k).2 ≤ t := Nat.sub_le _ _

/-- 702.82a: devour N: counters on entering = N per devoured creature -/
def devourCounters (n devoured : Nat) : Nat := n * devoured

theorem devour_zero (n : Nat) : devourCounters n 0 = 0 := by simp [devourCounters]
theorem devour_succ (n k : Nat) : devourCounters n (k + 1) = devourCounters n k + n := by
  simp [devourCounters, Nat.mul_succ]

/-- 702.82c: devour [quality]: only creatures with the quality may be devoured -/
def devourOK (q : GO → Bool) (g : Game) (pl : Nat) (ids : List Nat) : Bool :=
  decide ids.Nodup && ids.all (fun i => (findBf g i).any (fun o => o.p.ctrl == pl && o.p.isCreature && q o))

theorem devour_quality (q g pl ids i) (h : devourOK q g pl ids = true) (hi : i ∈ ids) :
    ∃ o, findBf g i = some o ∧ q o = true := by
  simp only [devourOK, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 i hi
  cases hf : findBf g i with
  | none => rw [hf] at this; cases this
  | some o => rw [hf] at this; simp only [Option.any_some, Bool.and_eq_true] at this; exact ⟨o, rfl, this.2⟩

end CR.CastCostVariants
