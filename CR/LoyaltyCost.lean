import CR.SBAP1
/-!
# 606.4-606.6 loyalty costs on the permanent record (R24)

The cost of a loyalty ability is a change of the permanent's loyalty counters (`SB.Perm.loyalty`,
the field the loop's damage and SBA rules read). Costs from several sources (the loyalty symbol,
additional costs, cost changes) are a list of signed amounts.
* 606.4  paying the cost puts on / removes that many loyalty counters (pay_loyalty)
* 606.5  several loyalty costs are combined into ONE cost first (payLoy reads the sum), so the
         order they are listed in never matters (pay_perm) and a +1 can offset a -2 (pay_combined)
* 606.6  a negative combined cost needs at least that many counters (pay_neg_needs), a
         non-negative one is always payable (pay_nonneg)
Not on the loop yet (GAPS 322): GameActivate.Ab has no loyalty part, so 606.3/606.4 are not
checked by the loop's `activate`.
-/
namespace CR.LoyaltyCost
open CR

/-- 606.5: the combined loyalty cost -/
def combine (cs : List Int) : Int := cs.sum

/-- 606.6: the permanent can pay the combined cost -/
def loyOK (p : SB.Perm) (cs : List Int) : Bool := decide (0 ≤ (p.loyalty : Int) + combine cs)

/-- 606.4/606.5/606.6: pay the combined cost, or nothing if it can't be paid -/
def payLoy (p : SB.Perm) (cs : List Int) : Option SB.Perm :=
  if loyOK p cs then some { p with loyalty := ((p.loyalty : Int) + combine cs).toNat } else none

/-- 606.4: after paying, the loyalty is exactly old + combined cost -/
theorem pay_loyalty (p p' : SB.Perm) (cs : List Int) (h : payLoy p cs = some p') :
    (p'.loyalty : Int) = p.loyalty + combine cs := by
  unfold payLoy at h; split at h
  · rename_i hk; cases h; simp only [loyOK, decide_eq_true_eq] at hk; simp [Int.toNat_of_nonneg hk]
  · cases h

/-- only the loyalty changes -/
theorem pay_only (p p' : SB.Perm) (cs : List Int) (h : payLoy p cs = some p') :
    p' = { p with loyalty := p'.loyalty } := by
  unfold payLoy at h; split at h
  · cases h; rfl
  · cases h

/-- 606.6: a negative combined cost bigger than the counters: can't be activated -/
theorem pay_neg_needs (p : SB.Perm) (cs : List Int) (h : (p.loyalty : Int) < -combine cs) : payLoy p cs = none := by
  have : loyOK p cs = false := by simp only [loyOK, decide_eq_false_iff_not]; omega
  simp [payLoy, this]

/-- 606.6: exactly enough counters is enough (a planeswalker may go to 0, then 704.5i) -/
theorem pay_exact_zero (p : SB.Perm) (cs : List Int) (h : (p.loyalty : Int) + combine cs = 0) :
    ∃ p', payLoy p cs = some p' ∧ p'.loyalty = 0 := by
  have : loyOK p cs = true := by simp only [loyOK, decide_eq_true_eq]; omega
  exact ⟨{ p with loyalty := 0 }, by simp [payLoy, this, h], rfl⟩

/-- 606.6: a non-negative cost can always be paid -/
theorem pay_nonneg (p : SB.Perm) (cs : List Int) (h : 0 ≤ combine cs) : (payLoy p cs).isSome = true := by
  have : loyOK p cs = true := by simp only [loyOK, decide_eq_true_eq]; omega
  simp [payLoy, this]

/-- 606.5: the order of the listed costs never matters -/
theorem pay_perm (p : SB.Perm) (cs cs' : List Int) (h : cs.Perm cs') : payLoy p cs = payLoy p cs' := by
  have : combine cs = combine cs' := by
    unfold combine; induction h with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l => simp; omega
    | trans _ _ i1 i2 => exact i1.trans i2
  simp [payLoy, loyOK, this]

/-- 606.5: costs are combined before 606.6 is checked: with loyalty 1, a -2 and a +1 (combined -1)
can be paid even though -2 alone could not -/
theorem pay_combined (p : SB.Perm) (h : p.loyalty = 1) :
    payLoy p [-2] = none ∧ (payLoy p [-2, 1]).isSome = true := by
  constructor
  · apply pay_neg_needs; simp [combine, h]
  · simp [payLoy, loyOK, combine, h]

/-- 606.5: splitting one cost into parts that sum to it changes nothing -/
theorem pay_split (p : SB.Perm) (a b : Int) : payLoy p [a, b] = payLoy p [a + b] := by
  simp [payLoy, loyOK, combine]

end CR.LoyaltyCost
