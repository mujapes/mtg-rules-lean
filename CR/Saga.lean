/-!
# 715 Sagas: chapter triggers
715.2b chapter N triggers when lore counters go from < N to ≥ N. Adding counters from a to b
triggers exactly the chapters in (a, b]. 715.3b read ahead: enters with chosen k counters =>
chapters ≤ k trigger as it enters (a = 0).
-/
namespace CR.Saga

def fired (chapters : List Nat) (a b : Nat) : List Nat := chapters.filter fun n => decide (a < n) && decide (n ≤ b)

/-- each chapter triggers at most once across consecutive additions a→b→c -/
theorem split (ch : List Nat) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (n : Nat) :
    (n ∈ fired ch a c) ↔ (n ∈ fired ch a b ∨ n ∈ fired ch b c) := by
  simp only [fired, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, h3, h4⟩; by_cases hb : n ≤ b
    · exact Or.inl ⟨hm, h3, hb⟩
    · exact Or.inr ⟨hm, by omega, h4⟩
  · rintro (⟨hm, h3, h4⟩ | ⟨hm, h3, h4⟩) <;> exact ⟨hm, by omega, by omega⟩

theorem not_both (ch : List Nat) (a b c n : Nat) (h : n ∈ fired ch a b) : n ∉ fired ch b c := by
  simp [fired] at *; omega

/-- removing counters (b < a) triggers nothing -/
theorem remove_none (ch : List Nat) (a b : Nat) (h : b ≤ a) : fired ch a b = [] := by
  simp [fired, List.filter_eq_nil_iff]; omega

/-- 702.155a read ahead: the turn it entered, a chapter triggers only if the lore count is
EXACTLY its number (so entering with k skips chapters below k) -/
def firedRA (chapters : List Nat) (enteredThisTurn : Bool) (a b : Nat) : List Nat :=
  if enteredThisTurn then (fired chapters a b).filter (· == b) else fired chapters a b

theorem read_ahead_skips (ch : List Nat) (k n : Nat) (hk : n < k) : n ∉ firedRA ch true 0 k := by
  simp [firedRA, fired]; intros; omega

theorem read_ahead_chosen (ch : List Nat) (k : Nat) (hk : k ∈ ch) (h1 : 1 ≤ k) : k ∈ firedRA ch true 0 k := by
  simp [firedRA, fired]; exact ⟨hk, by omega⟩

/-- later turns: normal 715.2b -/
theorem read_ahead_later (ch : List Nat) (a b : Nat) : firedRA ch false a b = fired ch a b := rfl
end CR.Saga
