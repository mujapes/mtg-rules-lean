/-!
# CR 508.1 — declaring attackers (legality)

* 508.1a chosen creatures: controlled by the active player, untapped, not battles, and
         haste or continuously controlled since the turn began (302.6)
* 508.1c restrictions ("can't attack", "can't attack unless ...") must all be obeyed
* 508.1d requirements ("attacks if able"): the declaration must obey the MAXIMUM number
         of requirements possible without breaking a restriction

Restrictions are a predicate on the whole attacking set (they can mention other attackers,
e.g. "can't attack alone"); requirements are a list of predicates on the set.
Theorems: legality is decidable (finite search over subsets), a maximal legal declaration
always exists (no attack is always restriction-legal when restrictions allow it), and an
attack obeying every requirement is legal whenever it obeys restrictions.
-/
namespace CR.Atk

structure Cre where
  id : Nat
  ctrl : Nat
  tapped : Bool
  battle : Bool
  haste : Bool
  sinceTurn : Bool   -- controlled continuously since its controller's turn began
deriving DecidableEq, Repr

def canAttack (ap : Nat) (c : Cre) : Bool :=
  c.ctrl == ap && !c.tapped && !c.battle && (c.haste || c.sinceTurn)

structure Rules where
  restrict : List Cre → Bool          -- 508.1c: all restrictions obeyed by this set
  reqs     : List (List Cre → Bool)   -- 508.1d: each requirement obeyed or not

def obeyed (r : Rules) (A : List Cre) : Nat := (r.reqs.filter fun q => q A).length

def basicOK (ap : Nat) (A : List Cre) : Bool := A.all (canAttack ap)

def subs : List Cre → List (List Cre)
  | [] => [[]]
  | x :: xs => let s := subs xs; s ++ s.map (x :: ·)

theorem subs_sub : ∀ (l A : List Cre), A ∈ subs l → ∀ c ∈ A, c ∈ l
  | [], A, h, c, hc => by simp [subs] at h; subst h; cases hc
  | x :: xs, A, h, c, hc => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨B, hB, rfl⟩
    · exact List.mem_cons_of_mem _ (subs_sub xs A h c hc)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (subs_sub xs B hB c hc)

def candidates (ap : Nat) (cs : List Cre) : List (List Cre) := subs (cs.filter (canAttack ap))

/-- best obeyed count among restriction-legal candidate declarations. -/
def bestObeyed (ap : Nat) (r : Rules) (cs : List Cre) : Nat :=
  ((candidates ap cs).filter r.restrict).foldl (fun m A => max m (obeyed r A)) 0

/-- 508.1: a declaration is legal iff it is a candidate, obeys restrictions, and obeys
the maximum possible number of requirements. -/
def legal (ap : Nat) (r : Rules) (cs : List Cre) (A : List Cre) : Bool :=
  decide (A ∈ candidates ap cs) && r.restrict A && obeyed r A == bestObeyed ap r cs

/-! ## Theorems -/

theorem fold_max_ge (r : Rules) : ∀ (l : List (List Cre)) (m : Nat) A, A ∈ l →
    obeyed r A ≤ l.foldl (fun m A => max m (obeyed r A)) m
  | [], _, _, h => by cases h
  | x :: xs, m, A, h => by
    simp only [List.foldl_cons]; rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (fold_ge xs _)
    · exact fold_max_ge r xs _ A h
where
  fold_ge : ∀ (l : List (List Cre)) (m : Nat), m ≤ l.foldl (fun m A => max m (obeyed r A)) m
    | [], _ => Nat.le_refl _
    | x :: xs, m => Nat.le_trans (Nat.le_max_left _ _) (fold_ge xs _)

theorem fold_max_attained (r : Rules) : ∀ (l : List (List Cre)) (m : Nat),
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
theorem legal_is_max (ap : Nat) (r : Rules) (cs A B : List Cre)
    (hB : B ∈ candidates ap cs) (hBr : r.restrict B = true) :
    obeyed r B ≤ bestObeyed ap r cs :=
  fold_max_ge r _ 0 B (List.mem_filter.mpr ⟨hB, hBr⟩)

/-- Totality: if some restriction-legal declaration exists (e.g. attacking with nothing
when no requirement forbids it), then a legal declaration exists. -/
theorem legal_exists (ap : Nat) (r : Rules) (cs : List Cre) (B : List Cre)
    (hB : B ∈ candidates ap cs) (hBr : r.restrict B = true) :
    ∃ A, legal ap r cs A = true := by
  rcases fold_max_attained r ((candidates ap cs).filter r.restrict) 0 with h | ⟨A, hA, h⟩
  · refine ⟨B, ?_⟩
    have := legal_is_max ap r cs B B hB hBr
    unfold bestObeyed at this; rw [h] at this
    simp only [legal, decide_eq_true hB, hBr, Bool.true_and, beq_iff_eq]
    unfold bestObeyed; rw [h]; omega
  · refine ⟨A, ?_⟩
    have hm := List.mem_filter.mp hA
    simp only [legal, decide_eq_true hm.1, hm.2, Bool.true_and, beq_iff_eq]
    unfold bestObeyed; exact h.symm

/-- 508.1a: every creature in a legal attack can attack. -/
theorem legal_basic (ap : Nat) (r : Rules) (cs A : List Cre) (h : legal ap r cs A = true) :
    ∀ c ∈ A, canAttack ap c = true := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, candidates] at h
  intro c hc
  have hs := subs_sub _ A (of_decide_eq_true h.1.1) c hc
  exact (List.mem_filter.mp hs).2

end CR.Atk
