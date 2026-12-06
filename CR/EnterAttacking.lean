import CR.GameValidStack
/-!
# 508.4 creatures put onto the battlefield attacking (GAPS 300)
-/
namespace CR.EnterAttacking
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (508.4): a new joinAtk entry for a creature on the battlefield makes it an attacker -/
theorem joined_attacks (s : CC) (e : Nat × Nat × Nat) (he : e ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (hb : onBfId s.c.ps.s.g e.1 = true) : e.1 ∈ (absorb s).atk := by
  by_cases hc : s.atk.contains e.1 = true
  · exact List.mem_append_left _ (List.contains_iff_mem.mp hc)
  · apply List.mem_append_right; apply List.mem_map.mpr
    exact ⟨e, List.mem_filter.mpr ⟨he, by simp_all⟩, rfl⟩

/-- THEOREM (508.4c): something that is not a creature on the battlefield never joins -/
theorem noncreature_never_joins (s : CC) (i : Nat) (hn : onBfId s.c.ps.s.g i = false)
    (ha : i ∉ s.atk) : i ∉ (absorb s).atk := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact ha h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    simp_all [List.mem_filter]

/-- THEOREM: absorbing never removes an attacker -/
theorem absorb_keeps (s : CC) : ∀ a ∈ s.atk, a ∈ (absorb s).atk := fun _ h => List.mem_append_left _ h

end CR.EnterAttacking
