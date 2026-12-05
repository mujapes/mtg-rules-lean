/-!
# 702.95 soulbond: pairing
* pair this with another unpaired creature you control (when either enters)
* a pair breaks if either leaves the battlefield, stops being a creature, or changes controller
  (702.95e); each creature is paired with at most one other
Pairs = list of (a, b).
-/
namespace CR.Soul

def paired (ps : List (Nat × Nat)) (x : Nat) : Bool := ps.any fun p => p.1 == x || p.2 == x

def pair (ps : List (Nat × Nat)) (a b : Nat) : List (Nat × Nat) :=
  if a != b && !paired ps a && !paired ps b then (a, b) :: ps else ps

/-- breaking: remove every pair containing x -/
def unpair (ps : List (Nat × Nat)) (x : Nat) : List (Nat × Nat) := ps.filter fun p => p.1 != x && p.2 != x

theorem no_self (ps : List (Nat × Nat)) (a : Nat) : pair ps a a = ps := by simp [pair]

theorem no_triangle (ps : List (Nat × Nat)) (a b : Nat) (h : paired ps a = true) : pair ps a b = ps := by
  simp [pair, h]

theorem unpair_free (ps : List (Nat × Nat)) (x : Nat) : paired (unpair ps x) x = false := by
  simp [paired, unpair]

/-- the partner also becomes unpaired (the pair breaks for both) -/
theorem partner_free (ps : List (Nat × Nat)) (a b : Nat) (h : paired ps a = false) (hb : paired ps b = false) (hab : a ≠ b) :
    paired (unpair (pair ps a b) a) b = false := by
  have : pair ps a b = (a, b) :: ps := by simp [pair, h, hb, hab]
  rw [this]; simp only [unpair, List.filter_cons]; simp
  simp [paired] at hb ⊢; intro x y hm _ _; exact hb x y hm
end CR.Soul
