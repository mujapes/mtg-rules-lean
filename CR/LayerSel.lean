import CR.CovLayerMap
/-!
# Affected sets read from earlier layers (611.3c / 613.1, 12-11 late)

Store rows of the loop's layer pass (Game.lsRowN for colour / keywords, Game.lsRowC for control) may carry a
selector tail `tb :: cn` (Game.lsSel): the row applies to every battlefield object that has every card-type bit of
tb and is controlled by cn (cn < 0: anyone), read from the object's current record = the layer-4 / layer-2 results
the loop wrote. "All creatures are black", "creatures you control have flying", "gain control of all artifacts".
-/
namespace CR.LayerSel
open CR CR.Gm CR.UNow

/-- THEOREM (611.3c, 613.1, on the one pass): a colour / keyword store row on "every object" with selector (tb, cn)
hits exactly the objects whose CURRENT value in the pass (the result of the earlier layers of the same pass) is on
the battlefield, has all type bits tb, is controlled by cn (cn < 0: anyone) and has the row's `need` bits -/
theorem rowN_hits (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV)
    (obj md v ts st cda src need tb cn : Int) (rest : List Int)
    (r : URow) (h : uN g rk L get put (obj :: rk :: md :: v :: ts :: st :: cda :: src :: need :: tb :: cn :: rest) = some r)
    (ho : obj < 0) (m : LayerMap.M CV) (j : Nat) :
    r.hits m j = ((m j).bf && ((m j).ty.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || (m j).ctrl == cn.toNat) &&
      (get (m j) &&& need.toNat) == need.toNat) := by
  simp only [uN] at h
  split at h
  · injection h with h; subst h
    simp [URow.hits, selU, Int.not_le.2 ho]
  · cases h

/-- THEOREM (611.3c, 613.1b, on the one pass): a control store row on "every object" with selector (tb, cn) hits
exactly the objects whose current value in the pass is on the battlefield, has all type bits tb, is controlled by
cn, and whose current controller is `need` (need < 0: any) -/
theorem rowC_hits (g : Game) (obj md v ts st cda src need tb cn : Int) (rest : List Int)
    (r : URow) (h : uC g (obj :: 2 :: md :: v :: ts :: st :: cda :: src :: need :: tb :: cn :: rest) = some r)
    (ho : obj < 0) (m : LayerMap.M CV) (j : Nat) :
    r.hits m j = ((m j).bf && ((m j).ty.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || (m j).ctrl == cn.toNat) &&
      (decide (need < 0) || (m j).ctrl == need.toNat)) := by
  simp only [uC] at h
  split at h
  · injection h with h; subst h
    simp [URow.hits, selU, Int.not_le.2 ho]
  · cases h

/-- 613.7 sort: own effects (all at key 0) then one store row -/
theorem order_one {χ : Type} (P : List (CEff χ)) (e : CEff χ)
    (hP : ∀ p ∈ P, ∀ q ∈ P, before p q = true)
    (hPQ : ∀ p ∈ P, before p e = true ∧ before e p = false) :
    order (P ++ [e]) = P ++ [e] := by
  have hz : (P ++ [e]).zipIdx = P.zipIdx ++ [(e, P.length)] := by rw [List.zipIdx_append]; simp
  have hm : (P.zipIdx ++ [(e, P.length)]).map (·.1) = P ++ [e] := by simp [List.map_append, List.zipIdx_map_fst]
  conv => rhs; rw [← hm]
  apply CovLayerMap.order_eq_of
  · rw [hz]
  · rw [List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_zipIdx] at hi hj
      simp only [List.getElem_zipIdx, List.zipIdxLE]
      have h1 := hP P[i] (List.getElem_mem hi) P[j] (List.getElem_mem hj)
      have h2 := hP P[j] (List.getElem_mem hj) P[i] (List.getElem_mem hi)
      simp [h1, h2]; omega
    · intro x hx y hy
      obtain ⟨x1, x2⟩ := x
      have hm1 : x1 ∈ P := by have := List.mem_zipIdx' hx; rw [this.2]; exact List.getElem_mem _
      have h := hPQ _ hm1
      simp at hy; subst hy; simp [List.zipIdxLE, h]

/-- THEOREM (613.1e with 611.3c, on the one pass): one colour store row and no own effects: s's colour is the
row applied to the pass's start (the row hits s iff its selector holds of s's current value, rowN_hits) -/
theorem col_one_row (g : Game) (s : SB.Perm) (r : URow) (hr : uRows g = [r]) (he : uOwn g (goOf g s) = []) :
    colNow g s = (r.g (uBase g.tbase g (goOf g s)) s.id).col := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_one]
end CR.LayerSel
