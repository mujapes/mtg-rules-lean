/-!
# 701.10 double / 701.11 triple as ONE "multiply by m" rule
The action is never "set to m*x": it is a modification of size (m-1)*x read at resolution
(701.10b-f), so it stacks with other effects as a +X/+0 / gain / add counters event.
* power/toughness: +X (negative power => -X, 701.10c: same formula on Int)
* life: gain or lose (701.10d), counters: add (701.10e), mana: add (701.10f)
-/
namespace CR.Mult

/-- the modification amount for multiplying x by m -/
def delta (m : Nat) (x : Int) : Int := (m - 1 : Int) * x

theorem mult_result (m : Nat) (x : Int)  : x + delta m x = m * x := by
  simp only [delta]; rw [Int.sub_mul]; omega

/-- 701.10c: doubling negative power is a -X modification -/
theorem double_neg (x : Int) (h : x < 0) : delta 2 x < 0 := by simp [delta]; omega

theorem double_zero : delta 2 0 = 0 := by simp [delta]

/-- doubling twice = multiplying by 4 (each reads the then-current value) -/
theorem double_double (x : Int) : (x + delta 2 x) + delta 2 (x + delta 2 x) = 4 * x := by
  simp [delta]; omega

/-- 701.11 triple then double = x6 -/
theorem triple_double (x : Int) : (x + delta 3 x) + delta 2 (x + delta 3 x) = 6 * x := by
  simp [delta]; omega
end CR.Mult
