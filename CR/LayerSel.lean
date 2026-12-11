import CR.CovLayerMap
/-!
# Affected sets read from earlier layers (611.3c / 613.1, 12-11 late)

Store rows of the loop's layer pass (Game.lsRowN for colour / keywords, Game.lsRowC for control) may carry a
selector tail `tb :: cn` (Game.lsSel): the row applies to every battlefield object that has every card-type bit of
tb and is controlled by cn (cn < 0: anyone), read from the object's current record = the layer-4 / layer-2 results
the loop wrote. "All creatures are black", "creatures you control have flying", "gain control of all artifacts".
-/
namespace CR.LayerSel
open CR CR.Gm

/-- THEOREM (611.3c, 613.1): a colour / keyword store row on "every object" with selector (tb, cn) hits exactly
the battlefield objects with all type bits tb, controlled by cn, whose current value has its `need` bits -/
theorem rowN_hits (g : Game) (rk : Nat) (L : Layer) (obj md v ts st cda src need tb cn : Int) (rest : List Int)
    (r : LayerMap.Row Nat) (h : lsRowN g rk L (obj :: rk :: md :: v :: ts :: st :: cda :: src :: need :: tb :: cn :: rest) = some r)
    (ho : obj < 0) (m : LayerMap.M Nat) (j : Nat) :
    r.hits m j = ((g.objs.any fun x => x.p.id == j && x.zone == .battlefield &&
      (x.p.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || x.p.ctrl == cn.toNat)) &&
      ((m j &&& need.toNat) == need.toNat)) := by
  simp only [lsRowN] at h
  split at h
  · injection h with h; subst h
    simp [LayerMap.Row.hits, lsSel, Int.not_le.2 ho]
  · cases h

/-- THEOREM (611.3c, 613.1b): a control store row on "every object" with selector (tb, cn) hits exactly the
battlefield objects with all type bits tb, controlled by cn, whose current controller is `need` (need < 0: any) -/
theorem rowC_hits (g : Game) (obj md v ts st cda src need tb cn : Int) (rest : List Int)
    (r : LayerMap.Row Nat) (h : lsRowC g (obj :: 2 :: md :: v :: ts :: st :: cda :: src :: need :: tb :: cn :: rest) = some r)
    (ho : obj < 0) (m : LayerMap.M Nat) (j : Nat) :
    r.hits m j = ((g.objs.any fun x => x.p.id == j && x.zone == .battlefield &&
      (x.p.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || x.p.ctrl == cn.toNat)) &&
      (decide (need < 0) || m j == need.toNat)) := by
  simp only [lsRowC] at h
  split at h
  · injection h with h; subst h
    simp [LayerMap.Row.hits, lsSel, Int.not_le.2 ho]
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

/-- THEOREM (613.1e with 611.3c, in the loop, no guard): one non-CDA colour store row with no colour condition
(`need` = 0, e.g. "all creatures [you control] are black"): s's colour = its own colour effects (Game.ceffs, in
order) over its layer-1 colour, then the row, which hits s iff s is a battlefield object of the selector's types
and controller (rowN_hits) -/
theorem col_one_row (g : Game) (s : SB.Perm) (r : LayerMap.Row Nat) (hr : lsAll g 5 .color = [r]) (hc : r.cda = false)
    (hn : ∀ c, r.need c = true) :
    colNow g s = r.g (((colEffs g s).map (LayerMap.lift s.id)).foldl (fun c e => e.f c) (CovLayerMap.colBase g s)) s.id := by
  have hl : r.layer = .color := CovLayerMap.lsAll_layer g 5 .color r (by rw [hr]; simp)
  have hpre : ∀ e ∈ colEffs g s, e.layer = .color ∧ e.ts = 0 ∧ e.ap = 0 ∧ e.pos = 0 := by
    intro e he; unfold colEffs at he; obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, rfl, rfl, rfl⟩
  unfold colNow; rw [hr]
  rw [PassIndep.pass_indep _ _ _ _ _ .color (fun e he => (hpre e he).1)
    (fun x hx => by simp at hx; subst hx; exact hl)
    (fun x hx => by simp at hx; subst hx; exact hc)
    (fun m e o => by
      unfold LayerMap.depR
      cases hk : LayerMap.rowOf [r] e with
      | none => rfl
      | some x =>
        have hm : x = r := by
          unfold LayerMap.rowOf at hk; split at hk
          · have := List.mem_of_getElem? hk; simpa using this
          · cases hk
        subst hm; simp [LayerMap.Row.hits, hn])]
  have hP : ∀ e ∈ (colEffs g s).map (LayerMap.lift s.id), e.layer = .color ∧ e.ts = 0 ∧ e.ap = 0 ∧ e.pos = 0 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact hpre x hx
  rw [show LayerMap.ces [r] = [LayerMap.Row.ce 0 r] from rfl]
  rw [order_one _ _ (fun p hp q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp; obtain ⟨k1, k2, k3, k4⟩ := hP q hq
      simp [before, h1, h2, h3, h4, k1, k2, k3, k4])
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp
      simp [before, LayerMap.Row.ce, LayerMap.rowKey, h1, h2, h3, h4, hl]
      cases r.res <;> simp <;> omega)]
  rw [List.foldl_append]; rfl
end CR.LayerSel
