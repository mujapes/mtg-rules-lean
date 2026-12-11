import CR.LayerType
import CR.LayerOrd
/-!
# The one layer pass (LayerType: `UNow.uNow`, `Gm.tyG` = its type projection): theorems across layers

The pass itself lives in LayerType (the loop's layer-4 reader `tyG` IS its projection). Here: the pass applies
layers in rank order and a higher-layer row reads the RESULT of the lower layers (611.3c / 613.1), whatever
the timestamps; e.g. "all creatures are black" (a layer-5 row with a creature selector) colours an object a
layer-4 row of the same pass has just made a creature.
-/
namespace CR.UNow
open CR CR.Gm CR.LayerMap

theorem charPass_filter_congr {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (c : χ) (es es' : List (CEff χ))
    (h : ∀ r, es.filter (·.layer.rank == r) = es'.filter (·.layer.rank == r)) :
    LayerPass.charPass dep isCDA c es = LayerPass.charPass dep isCDA c es' := by
  unfold LayerPass.charPass LayerPass.stepL; simp only [h]

/-- THEOREM (613.1 on the one pass): of two store rows in different layers the lower layer is applied first and
the higher row is applied to its RESULT (its affected set and existence read on that map), whatever their
timestamps, CDA flags or store order -/
theorem uPass_layers (ids : List Nat) (base : M CV) (a b : URow) (hl : a.layer.rank < b.layer.rank) :
    uPass ids base [] [a, b] = b.g (a.g base) := by
  unfold uPass
  rw [charPass_filter_congr _ _ _ _ [URow.ce 0 a, URow.ce 1 b]]
  · rw [LayerOrd.charPass_le1]
    · have ho : order [URow.ce 0 a, URow.ce 1 b] = [URow.ce 0 a, URow.ce 1 b] :=
        LayerMap.order_two _ _ (by simp [before, URow.ce, hl])
      rw [← ho, LayerPass.charPass_order, chars, ho]; rfl
    · intro r; simp only [List.filter_cons, List.filter_nil, URow.ce]
      by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2] <;> omega
  · intro r
    by_cases hr : r ∈ List.range' 1 10
    · rw [filter_flatMap_range _ _ r hr]
      simp only [List.nil_append, uCes, List.zipIdx, List.zipIdxTR, List.map, List.filter_cons, List.filter_nil, URow.ce]
      by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2, order] <;> omega
    · rw [filter_out_range _ _ r hr]
      have := LayerPass.rank_range a.layer; have := LayerPass.rank_range b.layer
      simp only [List.filter_cons, List.filter_nil, URow.ce]
      simp at hr
      by_cases h1 : a.layer.rank = r <;> by_cases h2 : b.layer.rank = r <;> simp [h1, h2] <;> omega

/-- THEOREM (611.3c + 613.1, the honest cross-layer selector): a layer-5 colour row selecting by card type, after
a layer-4 row in the same pass: the colour row's affected set is read on the TYPES THE LAYER-4 ROW PRODUCED
(object j gets the colour exactly when j is, after layer 4, on the battlefield with the selected types) -/
theorem colour_reads_types (ids : List Nat) (base : M CV) (t : TRow) (c : URow) (hc : c.layer = .color)
    (hneg : c.tgt < 0) (hal : c.alive ((uTr t).g base) = true) (j : Nat) :
    uPass ids base [] [uTr t, c] j =
      if c.need ((uTr t).g base j) then c.f ((uTr t).g base j) else (uTr t).g base j := by
  rw [uPass_layers _ _ _ _ (by simp [uTr, hc, Layer.rank])]
  simp only [URow.g, URow.hits, show ¬ (0 ≤ c.tgt) from by omega, ite_false, hal, Bool.true_and]
  rfl

end CR.UNow
