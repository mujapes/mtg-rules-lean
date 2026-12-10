/-!
# 107.15 chapter symbols (Saga): which chapter abilities trigger when lore counters are added

107.15a "{rN}—[Effect]" triggers "when one or more lore counters are put onto this Saga, if the number
of lore counters on it was less than N and became at least N". 107.15b "{rN1}, {rN2}—" is both.
Standalone on counts (the Game keeps lore in SB.Perm.lore); stated for every count and every list
of chapter numbers.
-/
namespace CR.SagaChapter

/-- 107.15a: chapter n triggers when the lore count goes from a to b -/
def fires (a b n : Nat) : Bool := decide (a < n ∧ n ≤ b)

/-- the chapters of a Saga (chapter numbers, 107.15b lists each number once per symbol) that trigger -/
def fired (chs : List Nat) (a b : Nat) : List Nat := chs.filter (fires a b)

/-- 107.15a: no counters added (or removed): nothing triggers -/
theorem none_without_increase (chs : List Nat) (a b : Nat) (h : b ≤ a) : fired chs a b = [] := by
  unfold fired; rw [List.filter_eq_nil_iff]; intro n _; simp [fires]; omega

/-- 107.15a: adding k counters triggers exactly the chapters in (a, a + k] -/
theorem fired_iff (chs : List Nat) (a k n : Nat) : n ∈ fired chs a (a + k) ↔ n ∈ chs ∧ a < n ∧ n ≤ a + k := by
  simp [fired, fires]

/-- a chapter already reached never triggers again from later increases -/
theorem reached_never_again (a b n : Nat) (h : n ≤ a) : fires a b n = false := by
  simp [fires]; omega

/-- two increases in a row trigger each chapter at most once: never both times -/
theorem not_twice (a b c n : Nat) (hab : a ≤ b) : ¬ (fires a b n = true ∧ fires b c n = true) := by
  simp [fires]; omega

/-- adding counters in two steps triggers, over both steps, exactly the chapters one step would -/
theorem split_steps (a b c n : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (fires a b n || fires b c n) = fires a c n := by
  unfold fires; by_cases h1 : n ≤ b <;> by_cases h2 : a < n <;> by_cases h3 : n ≤ c <;> simp_all <;> omega

/-- 107.15b: "{rN1}, {rN2}" is the two abilities: both trigger when both thresholds are crossed -/
theorem two_symbols (a b n1 n2 : Nat) (h1 : a < n1 ∧ n1 ≤ b) (h2 : a < n2 ∧ n2 ≤ b) :
    fired [n1, n2] a b = [n1, n2] := by
  simp [fired, fires, h1, h2]

end CR.SagaChapter
