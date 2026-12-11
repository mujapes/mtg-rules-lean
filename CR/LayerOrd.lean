import CR.LayerMap
/-!
# 613.1 across layers on the map pass: rows of different layers apply in layer order

`LayerMap.pass` (and every pass built on `LayerPass.charPass`) applies layers 1..10 in rank order, each layer on
the map the lower layers produced. The lemmas here make that usable: when no two effects share a layer, the
dependency relation and the CDA flag play no role (613.8a(a): dependency never crosses layers), and the pass is
the plain fold in layer order. `layer_order`: a lower-layer row is applied first and a higher-layer row reads
its RESULT (its affected set `hits` is evaluated on the map after the lower layer, 611.3c / 613.1).
-/
namespace CR.LayerOrd
open CR CR.LayerMap
variable {α : Type}

theorem stepL_le1 (dep : α → CEff α → CEff α → Bool) (isCDA) (es : List (CEff α)) (c : α) (r : Nat)
    (h : (es.filter (·.layer.rank == r)).length ≤ 1) :
    LayerPass.stepL dep isCDA es c r = LayerPass.stepL LayerPass.noDep LayerPass.noCDA es c r := by
  unfold LayerPass.stepL
  generalize es.filter (·.layer.rank == r) = L at h ⊢
  match L, h with
  | [], _ => rfl
  | [e], _ =>
    cases hc : isCDA e
    · simp [hc, LayerPass.noCDA, LayerPass.grp, sched, takeBest]
    · simp [hc, LayerPass.noCDA, LayerPass.grp, sched, takeBest]

theorem charPass_le1 (dep : α → CEff α → CEff α → Bool) (isCDA) (base : α) (es : List (CEff α))
    (h : ∀ r, (es.filter (·.layer.rank == r)).length ≤ 1) :
    LayerPass.charPass dep isCDA base es = LayerPass.charPass LayerPass.noDep LayerPass.noCDA base es := by
  unfold LayerPass.charPass
  have : LayerPass.stepL dep isCDA es = LayerPass.stepL LayerPass.noDep LayerPass.noCDA es := by
    funext c r; exact stepL_le1 dep isCDA es c r (h r)
  rw [this]

/-- THEOREM (613.1, every characteristic on the map pass): of two rows in DIFFERENT layers the lower layer is
applied first and the higher one is applied to its result (what the higher row applies to is read on the map
the lower layer produced), whatever their timestamps, CDA flags or store order -/
theorem layer_order (ids : List Nat) (base : M α) (i : Nat) (a b : Row α) (hl : a.layer.rank < b.layer.rank) :
    pass ids base i [] [a, b] = b.g (a.g base) := by
  unfold pass; simp only [List.map_nil, List.nil_append, ces_two]
  have ho : order [Row.ce 0 a, Row.ce 1 b] = [Row.ce 0 a, Row.ce 1 b] := order_two _ _ (by simp [before, Row.ce, hl])
  rw [ho, charPass_le1]
  · rw [← ho, LayerPass.charPass_order, chars, ho]; rfl
  · intro r; simp only [List.filter_cons, List.filter_nil, Row.ce]
    by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2] <;> omega

/-- the same with the rows stored the other way round -/
theorem layer_order' (ids : List Nat) (base : M α) (i : Nat) (a b : Row α) (hl : a.layer.rank < b.layer.rank) :
    pass ids base i [] [b, a] = b.g (a.g base) := by
  unfold pass; simp only [List.map_nil, List.nil_append, ces_two]
  have ho : order [Row.ce 0 b, Row.ce 1 a] = [Row.ce 1 a, Row.ce 0 b] := by
    unfold order; simp [List.mergeSort, List.merge, before, Row.ce]; omega
  rw [ho, charPass_le1]
  · rw [← ho, LayerPass.charPass_order, chars, ho]; rfl
  · intro r; simp only [List.filter_cons, List.filter_nil, Row.ce]
    by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2] <;> omega

end CR.LayerOrd
