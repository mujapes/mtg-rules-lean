/-!
# Generic declaration (508.1 / 509.1 share it)
A declaration = subset of eligible choices, obeying restrictions (508.1c/509.1b) and
the MAXIMUM number of requirements (508.1d/509.1c). Proved once for any choice type.
-/
namespace CR.Decl
variable {α : Type} [DecidableEq α]

structure Rules (α : Type) where
  restrict : List α → Bool          -- 508.1c: all restrictions obeyed by this set
  reqs     : List (List α → Bool)   -- 508.1d: each requirement obeyed or not

def obeyed (r : Rules α) (A : List α) : Nat := (r.reqs.filter fun q => q A).length


def subs : List α → List (List α)
  | [] => [[]]
  | x :: xs => let s := subs xs; s ++ s.map (x :: ·)

theorem subs_sub : ∀ (l A : List α), A ∈ subs l → ∀ c ∈ A, c ∈ l
  | [], A, h, c, hc => by simp [subs] at h; subst h; cases hc
  | x :: xs, A, h, c, hc => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨B, hB, rfl⟩
    · exact List.mem_cons_of_mem _ (subs_sub xs A h c hc)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (subs_sub xs B hB c hc)

def candidates (cs : List α) : List (List α) := subs cs

/-- best obeyed count among restriction-legal candidate declarations. -/
def bestObeyed (r : Rules α) (cs : List α) : Nat :=
  ((candidates cs).filter r.restrict).foldl (fun m A => max m (obeyed r A)) 0

/-- 508.1: a declaration is legal iff it is a candidate, obeys restrictions, and obeys
the maximum possible number of requirements. -/
def legal (r : Rules α) (cs : List α) (A : List α) : Bool :=
  decide (A ∈ candidates cs) && r.restrict A && obeyed r A == bestObeyed r cs

/-! ## Theorems -/

theorem fold_max_ge (r : Rules α) : ∀ (l : List (List α)) (m : Nat) A, A ∈ l →
    obeyed r A ≤ l.foldl (fun m A => max m (obeyed r A)) m
  | [], _, _, h => by cases h
  | x :: xs, m, A, h => by
    simp only [List.foldl_cons]; rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (fold_ge xs _)
    · exact fold_max_ge r xs _ A h
where
  fold_ge : ∀ (l : List (List α)) (m : Nat), m ≤ l.foldl (fun m A => max m (obeyed r A)) m
    | [], _ => Nat.le_refl _
    | x :: xs, m => Nat.le_trans (Nat.le_max_left _ _) (fold_ge xs _)

theorem fold_max_attained (r : Rules α) : ∀ (l : List (List α)) (m : Nat),
    l.foldl (fun m A => max m (obeyed r A)) m = m ∨ ∃ A ∈ l, l.foldl (fun m A => max m (obeyed r A)) m = obeyed r A
  | [], _ => Or.inl rfl
  | x :: xs, m => by
    simp only [List.foldl_cons]
    rcases fold_max_attained r xs (max m (obeyed r x)) with h | ⟨A, hA, h⟩
    · rw [h]; rcases Nat.le_total m (obeyed r x) with hm | hm
      · exact Or.inr ⟨x, List.mem_cons_self .., Nat.max_eq_right hm⟩
      · exact Or.inl (Nat.max_eq_left hm)
    · exact Or.inr ⟨A, List.mem_cons_of_mem _ hA, h⟩

/-- No legal declaration ever obeys more requirements than the best (508.1d is a maximum). -/
theorem legal_is_max (r : Rules α) (cs A B : List α)
    (hB : B ∈ candidates cs) (hBr : r.restrict B = true) :
    obeyed r B ≤ bestObeyed r cs :=
  fold_max_ge r _ 0 B (List.mem_filter.mpr ⟨hB, hBr⟩)

/-- Totality: if some restriction-legal declaration exists (e.g. attacking with nothing
when no requirement forbids it), then a legal declaration exists. -/
theorem legal_exists (r : Rules α) (cs : List α) (B : List α)
    (hB : B ∈ candidates cs) (hBr : r.restrict B = true) :
    ∃ A, legal r cs A = true := by
  rcases fold_max_attained r ((candidates cs).filter r.restrict) 0 with h | ⟨A, hA, h⟩
  · refine ⟨B, ?_⟩
    have := legal_is_max r cs B B hB hBr
    unfold bestObeyed at this; rw [h] at this
    simp only [legal, decide_eq_true hB, hBr, Bool.true_and, beq_iff_eq]
    unfold bestObeyed; rw [h]; omega
  · refine ⟨A, ?_⟩
    have hm := List.mem_filter.mp hA
    simp only [legal, decide_eq_true hm.1, hm.2, Bool.true_and, beq_iff_eq]
    unfold bestObeyed; exact h.symm


theorem legal_sub (r : Rules α) (cs A : List α) (h : legal r cs A = true) : ∀ c ∈ A, c ∈ cs := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, candidates] at h
  exact subs_sub _ A (of_decide_eq_true h.1.1)

end CR.Decl
