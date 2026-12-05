/-!
# 701.59 collect evidence N: exile any number of cards from your graveyard with total MV ≥ N
It is a cost or a choice; it can't be done if the whole graveyard sums below N.
-/
namespace CR.Evid

def total (mv : Nat → Nat) (l : List Nat) : Nat := (l.map mv).sum

/-- chosen = distinct graveyard cards with total ≥ N -/
def ok (mv : Nat → Nat) (gy chosen : List Nat) (n : Nat) : Prop :=
  chosen.Nodup ∧ chosen ⊆ gy ∧ n ≤ total mv chosen

/-- possible iff the whole graveyard (distinct cards) reaches N -/
theorem possible_whole (mv : Nat → Nat) (gy : List Nat) (n : Nat) (hd : gy.Nodup) (h : n ≤ total mv gy) :
    ok mv gy gy n := ⟨hd, List.Subset.refl _, h⟩

theorem psum {l1 l2 : List Nat} (p : l1.Perm l2) : l1.sum = l2.sum := by
  induction p <;> simp_all <;> omega

theorem total_le (mv : Nat → Nat) : ∀ (gy chosen : List Nat), chosen.Nodup → chosen ⊆ gy → gy.Nodup →
    total mv chosen ≤ total mv gy
  | _, [], _, _, _ => by simp [total]
  | gy, a :: t, hd, hs, hg => by
    have ha : a ∈ gy := hs (List.mem_cons_self ..)
    have hp := List.perm_cons_erase ha
    have hd' := List.nodup_cons.mp hd
    have ht : t ⊆ gy.erase a := by
      intro x hx
      have hxa : x ≠ a := fun e => hd'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs (List.mem_cons_of_mem _ hx))
    have ih := total_le mv (gy.erase a) t hd'.2 ht (hg.erase a)
    have e : total mv gy = mv a + total mv (gy.erase a) := by
      unfold total; rw [psum (hp.map mv)]; simp
    simp only [total, List.map_cons, List.sum_cons] at ih e ⊢; omega

/-- impossible when the whole graveyard sums below N -/
theorem impossible (mv : Nat → Nat) (gy chosen : List Nat) (n : Nat) (hg : gy.Nodup) (h : total mv gy < n) :
    ¬ ok mv gy chosen n := by
  intro ⟨hd, hs, hn⟩; have := total_le mv gy chosen hd hs hg; omega

theorem zero_free (mv : Nat → Nat) (gy : List Nat) : ok mv gy [] 0 := by simp [ok, total]
end CR.Evid
