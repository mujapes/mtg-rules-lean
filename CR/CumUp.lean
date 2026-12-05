/-!
# 702.24 cumulative upkeep
At the beginning of your upkeep: put an age counter on it, then you may pay the cost once
per age counter; if you don't, sacrifice it (702.24a). Several instances share age counters (702.24b).
-/
namespace CR.Cum

structure S where
  age : Nat
  onBf : Bool := true

/-- `pay` = whether the player pays; returns the new state and the total paid (in cost units) -/
def upkeep (pay : Bool) (s : S) : S × Nat :=
  let a := s.age + 1
  if pay then ({ s with age := a }, a) else ({ s with age := a, onBf := false }, 0)

theorem cost_grows (s : S) : (upkeep true s).2 = s.age + 1 := rfl
theorem decline_sacrifices (s : S) : (upkeep false s).1.onBf = false := rfl

/-- total paid over k paid upkeeps from 0 counters = 1+2+...+k -/
def run : Nat → S → Nat
  | 0, _ => 0
  | k+1, s => (upkeep true s).2 + run k (upkeep true s).1

theorem run_total (k : Nat) : ∀ a, run k ⟨a, true⟩ * 2 = k * (2 * a + k + 1) := by
  induction k with
  | zero => intro a; simp [run]
  | succ k ih =>
    intro a; simp only [run, upkeep, ite_true]
    have := ih (a + 1)
    rw [Nat.add_mul, this]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm, Nat.mul_left_comm]; omega
end CR.Cum
