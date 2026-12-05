/-!
# 702.93 undying / 702.79 persist as ONE rule: "When this dies, if it had no [K] counters on it,
return it to the battlefield under its owner's control with a [K] counter on it."
undying K = +1/+1, persist K = minus-one. Intervening if (603.4) on LKI counters (603.10a).
Returns as a NEW object (400.7) with exactly one K counter (other counters gone).
-/
namespace CR.Und

structure Obj where
  plus : Nat
  minus : Nat

inductive K where | plus | minus

def has (k : K) (o : Obj) : Bool := match k with | .plus => o.plus != 0 | .minus => o.minus != 0

/-- result: the returned object (new) or none -/
def dieReturn (k : K) (lki : Obj) : Option Obj :=
  if has k lki then none else some (match k with | .plus => ⟨1, 0⟩ | .minus => ⟨0, 1⟩)

theorem returns_once (k : K) (o o' : Obj) (h : dieReturn k o = some o') : dieReturn k o' = none := by
  unfold dieReturn at *; split at h <;> cases k <;> simp_all [has] <;> subst h <;> decide

/-- both undying and persist: it returns once, then the counter stops it,
unless something removes the counter (e.g. 704.5q annihilation of plus and minus counters) -/
theorem annihilation_resets (k : K) : dieReturn k ⟨0, 0⟩ ≠ none := by
  cases k <;> simp [dieReturn, has]

theorem returned_counter (k : K) (o o' : Obj) (h : dieReturn k o = some o') : has k o' = true := by
  unfold dieReturn at h; split at h <;> cases k <;> simp_all [has] <;> subst h <;> decide
end CR.Und
