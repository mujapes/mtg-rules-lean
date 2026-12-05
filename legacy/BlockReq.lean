/-! 509.1c: a block declaration must obey restrictions and, among those, maximise the
number of obeyed requirements. Claim: a maximal legal declaration always exists,
because the empty declaration (no blocks) obeys every restriction and the set of
declarations is finite. (Uniqueness is NOT claimed: ties are a player choice.) -/

variable {D : Type}

/-- best declaration in a list by score -/
def best (score : D → Nat) : D → List D → D
  | d, [] => d
  | d, x :: xs => best score (if score x > score d then x else d) xs

theorem best_ge (score : D → Nat) :
    ∀ (xs : List D) (d : D), score d ≤ score (best score d xs) ∧
      ∀ y ∈ xs, score y ≤ score (best score d xs) := by
  intro xs
  induction xs with
  | nil => intro d; simp [best]
  | cons x xs ih =>
    intro d
    simp only [best]
    by_cases hc : score x > score d
    · rw [if_pos hc] at *
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by omega, ?_⟩
      intro y hy
      cases hy with
      | head => exact h1
      | tail _ hy => exact h2 y hy
    · rw [if_neg hc] at *
      obtain ⟨h1, h2⟩ := ih d
      refine ⟨h1, ?_⟩
      intro y hy
      cases hy with
      | head => omega
      | tail _ hy => exact h2 y hy

theorem best_mem (score : D → Nat) :
    ∀ (xs : List D) (d : D), best score d xs = d ∨ best score d xs ∈ xs := by
  intro xs
  induction xs with
  | nil => intro d; simp [best]
  | cons x xs ih =>
    intro d; simp only [best]
    rcases ih (if score x > score d then x else d) with h | h
    · rw [h]; split
      · right; simp
      · left; rfl
    · right; exact List.mem_cons_of_mem _ h

/-- 509.1c existence: legal = empty declaration `e` plus a finite list of other legal ones -/
theorem maximal_exists (score : D → Nat) (e : D) (legal : List D) :
    ∃ d, (d = e ∨ d ∈ legal) ∧ score e ≤ score d ∧ ∀ y ∈ legal, score y ≤ score d :=
  ⟨best score e legal, best_mem score legal e, (best_ge score legal e).1,
    (best_ge score legal e).2⟩
