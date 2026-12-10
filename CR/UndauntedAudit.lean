import CR.Undaunted

namespace CR.Undaunted
open CR CR.Gm

/-- Adding an instance of undaunted cannot increase the final generic cost. -/
theorem generic_succ_le (g : Game) (me k : Nat) (base : Cost)
    (adds : List Cost) (incr otherRed : Nat) :
    (undauntedTotal g me (k + 1) base adds incr otherRed).generic ≤
    (undauntedTotal g me k base adds incr otherRed).generic := by
  rw [generic_eq, generic_eq]
  apply Nat.sub_le_sub_left
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _

/-- If reductions cover the generic requirement, only the colored cost remains. -/
theorem generic_zero_of_enough_reduction (g : Game) (me k : Nat) (base : Cost)
    (adds : List Cost) (incr otherRed : Nat)
    (h : (addAll base adds).generic + incr ≤ otherRed + red g me k) :
    (undauntedTotal g me k base adds incr otherRed).generic = 0 :=
  total_generic_big base adds incr (otherRed + red g me k) h

end CR.Undaunted
