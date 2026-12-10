import CR.Replace
/-!
# R90: 616.1e, 616.1f, 616.2 on the replacement machine (CR.Replace `cands` / `replaceF`)
-/
namespace CR.Cov616
open CR
variable {ε : Type}

/-- 616.1e: when no earlier class (616.1a-d) is present, any applicable effect may be chosen -/
theorem any_same_tier (rs : List (Rep ε)) (e : ε) (r : Rep ε) (hr : r ∈ rs) (ha : r.applies e = true)
    (ht : ∀ q ∈ rs, q.applies e = true → q.tier = r.tier) : r ∈ cands rs e := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (cands_nonempty rs e r hr ha)
  have hc' := hc
  unfold cands at hc' ⊢
  simp only [List.mem_filter, beq_iff_eq] at hc' ⊢
  obtain ⟨⟨hcm, hca⟩, hct⟩ := hc'
  exact ⟨⟨hr, ha⟩, by rw [← hct, ht c hcm hca]⟩

/-- 616.1f: once the chosen effect is applied, the process repeats on the modified event with only
the effects not yet used -/
theorem repeat_step (pick : List (Rep ε) → ε → Nat) (n : Nat) (rs : List (Rep ε)) (e e' : ε)
    (c : Rep ε) (cs : List (Rep ε)) (hc : cands rs e = c :: cs)
    (hr : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e') :
    replaceF pick (n + 1) rs e =
      replaceF pick n (rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) e) c).tag)) e' := by
  simp only [replaceF, hc, hr]

/-- 616.2: an unused effect that did not apply to the original event but applies to the modified
one is now applicable: the next step has a candidate -/
theorem becomes_applicable (rest : List (Rep ε)) (e' : ε) (q : Rep ε) (hq : q ∈ rest)
    (ha : q.applies e' = true) : cands rest e' ≠ [] :=
  cands_nonempty rest e' q hq ha
end CR.Cov616
