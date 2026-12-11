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


/-! ## 613.3 / 613.7 / 613.8 on the one pass (store rows of one layer) -/

/-- the one pass with no own effects is the general pass over the store rows in 613.7 order -/
theorem uPass_rows (ids : List Nat) (base : M CV) (rs : List URow) :
    uPass ids base [] rs = LayerPass.charPass (depU ids rs) (cdaU rs) base (order (uCes rs)) := by
  unfold uPass
  apply charPass_filter_congr
  intro r
  rw [SortFilter.filter_order]
  by_cases hr : r ∈ List.range' 1 10
  · rw [filter_flatMap_range _ _ r hr, List.nil_append]
  · rw [filter_out_range _ _ r hr]
    symm; rw [List.filter_eq_nil_iff.2]
    · simp [order]
    · intro e _; have := LayerPass.rank_range e.layer; simp at hr ⊢; intro h; rw [h] at this; omega

theorem uCes_two (a b : URow) : uCes [a, b] = [URow.ce 0 a, URow.ce 1 b] := rfl
theorem uRowOf_0 (a b : URow) : uRowOf [a, b] (URow.ce 0 a) = some a := by simp [uRowOf, URow.ce]
theorem uRowOf_1 (a b : URow) : uRowOf [a, b] (URow.ce 1 b) = some b := by simp [uRowOf, URow.ce]

/-- THEOREM (613.3 on the one pass): in one layer a CDA row is applied before a non-CDA row even when the CDA row
is NEWER -/
theorem uPass_cda_first (ids : List Nat) (base : M CV) (n c : URow) (hl : n.layer = c.layer)
    (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    uPass ids base [] [n, c] = n.g (c.g base) := by
  rw [uPass_rows, uCes_two, LayerMap.order_two _ _ (by simp [before, URow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ n.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [URow.ce, hl])]
  have h1 : [URow.ce 0 n, URow.ce 1 c].filter (cdaU [n, c]) = [URow.ce 1 c] := by
    simp [cdaU, uRowOf_0, uRowOf_1, hn, hc]
  have h2 : [URow.ce 0 n, URow.ce 1 c].filter (fun e => !cdaU [n, c] e) = [URow.ce 0 n] := by
    simp [cdaU, uRowOf_0, uRowOf_1, hn, hc]
  rw [h1, h2]; rfl

/-- THEOREM (613.7 on the one pass): two non-CDA rows of one layer on fixed objects apply in timestamp order -/
theorem uPass_ts_order (ids : List Nat) (base : M CV) (a b : URow) (hl : a.layer = b.layer)
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts < b.ts) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive base) (hbl : ∀ m, b.alive m = b.alive base) :
    uPass ids base [] [a, b] = b.g (a.g base) := by
  rw [uPass_rows, uCes_two, LayerMap.order_two _ _ (by simp [before, URow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [URow.ce, hl])]
  have h1 : [URow.ce 0 a, URow.ce 1 b].filter (cdaU [a, b]) = [] := by simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  have h2 : [URow.ce 0 a, URow.ce 1 b].filter (fun e => !cdaU [a, b] e) = [URow.ce 0 a, URow.ce 1 b] := by
    simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  have dz : ∀ m o, LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) m (URow.ce 0 a) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_0, URow.hits, hta, hal]
  have dz1 : ∀ m o, LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) m (URow.ce 1 b) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_1, URow.hits, htb, hbl]
  generalize hD : LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) = D
  rw [hD] at dz dz1
  have bt : better D base [URow.ce 0 a, URow.ce 1 b] (URow.ce 0 a) (URow.ce 1 b) = true := by
    simp only [better, depRank, ready, List.any_cons, List.any_nil, dz, dz1, Bool.and_false, Bool.or_false, Bool.not_false, if_true]
    simp [URow.ce, Nat.le_of_lt hts]
  show (sched D 2 base [URow.ce 0 a, URow.ce 1 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

/-- THEOREM (613.8a-b on the one pass): b (older) applies to objects chosen by their current value and a changes
which objects that is, while b changes neither a's existence nor what a applies to: a is applied FIRST -/
theorem uPass_dep_first (ids : List Nat) (base : M CV) (b a : URow) (hl : b.layer = a.layer)
    (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ ids, b.hits base j ≠ b.hits (a.g base) j)
    (hi : ∀ j ∈ ids, a.hits (b.g base) j = a.hits base j) (hia : a.alive (b.g base) = a.alive base) :
    uPass ids base [] [b, a] = b.g (a.g base) := by
  rw [uPass_rows, uCes_two, LayerMap.order_two _ _ (by simp [before, URow.ce, hl, hts])]
  rw [LayerMap.charPass_one _ _ _ _ b.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [URow.ce, hl])]
  have h1 : [URow.ce 0 b, URow.ce 1 a].filter (cdaU [b, a]) = [] := by simp [cdaU, uRowOf_0, uRowOf_1, hb, ha]
  have h2 : [URow.ce 0 b, URow.ce 1 a].filter (fun e => !cdaU [b, a] e) = [URow.ce 0 b, URow.ce 1 a] := by
    simp [cdaU, uRowOf_0, uRowOf_1, hb, ha]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  generalize hD : LayerPass.depA (depU ids [b, a]) (cdaU [b, a]) = D
  have dab : D base (URow.ce 1 a) (URow.ce 0 b) = false := by
    subst hD
    have hany : (ids.any fun j => a.hits base j != a.hits ((URow.ce 0 b).f base) j) = false := by
      simp only [List.any_eq_false]; intro j hj; simp [URow.ce, hi j hj]
    have hu := uRowOf_1 b a
    simp only [LayerPass.depA, depU, hu]
    simp only [URow.ce] at hany ⊢
    simp [hany, hia]
  have dba : D base (URow.ce 0 b) (URow.ce 1 a) = true := by
    subst hD
    obtain ⟨j, hj, hne⟩ := hd
    have hany : (ids.any fun j => b.hits base j != b.hits ((URow.ce 1 a).f base) j) = true :=
      List.any_eq_true.2 ⟨j, hj, by simpa [URow.ce] using hne⟩
    simp only [LayerPass.depA, depU, cdaU, uRowOf_0, uRowOf_1, hany, ha, hb, Option.any_some, Bool.or_true, Bool.and_true]
    simp [URow.ce, hl]
  have ra : ready D base [URow.ce 0 b, URow.ce 1 a] (URow.ce 1 a) = true := by
    simp only [ready, List.any_cons, List.any_nil, dab, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false]
  have rb : ready D base [URow.ce 0 b, URow.ce 1 a] (URow.ce 0 b) = false := by
    have hne : ((URow.ce 1 a).ts != (URow.ce 0 b).ts) = true := by simp [URow.ce]; omega
    simp only [ready, List.any_cons, List.any_nil, dba, hne, bne_self_eq_false, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true]
  have bt : better D base [URow.ce 0 b, URow.ce 1 a] (URow.ce 0 b) (URow.ce 1 a) = false := by
    simp [better, depRank, ra, rb]; split <;> simp
  show (sched D 2 base [URow.ce 0 b, URow.ce 1 a]).1 = _
  simp only [sched, takeBest, bt, Bool.false_eq_true, ite_false]
  rfl

/-- THEOREM (613.7n on the one pass): two rows of one layer with the SAME timestamp on fixed objects, one from a
static ability (res = false), one from a resolving spell or ability: the static ability's effect is applied first,
whatever the store order -/
theorem uPass_static_first (ids : List Nat) (base : M CV) (b a : URow) (hl : a.layer = b.layer)
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts = b.ts) (hra : a.res = false) (hrb : b.res = true)
    (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive base) (hbl : ∀ m, b.alive m = b.alive base) :
    uPass ids base [] [b, a] = b.g (a.g base) := by
  rw [uPass_rows, uCes_two]
  have ho : order [URow.ce 0 b, URow.ce 1 a] = [URow.ce 1 a, URow.ce 0 b] := by
    unfold order; simp [List.mergeSort, List.merge, before, URow.ce, hl, hts, hra, hrb]
  rw [ho]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [URow.ce, hl])]
  have h1 : [URow.ce 1 a, URow.ce 0 b].filter (cdaU [b, a]) = [] := by simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  have h2 : [URow.ce 1 a, URow.ce 0 b].filter (fun e => !cdaU [b, a] e) = [URow.ce 1 a, URow.ce 0 b] := by
    simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  have dz : ∀ m o, LayerPass.depA (depU ids [b, a]) (cdaU [b, a]) m (URow.ce 1 a) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_1, URow.hits, hta, hal]
  have dz1 : ∀ m o, LayerPass.depA (depU ids [b, a]) (cdaU [b, a]) m (URow.ce 0 b) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_0, URow.hits, htb, hbl]
  generalize hD : LayerPass.depA (depU ids [b, a]) (cdaU [b, a]) = D
  rw [hD] at dz dz1
  have bt : better D base [URow.ce 1 a, URow.ce 0 b] (URow.ce 1 a) (URow.ce 0 b) = true := by
    simp only [better, depRank, ready, List.any_cons, List.any_nil, dz, dz1, Bool.and_false, Bool.or_false, Bool.not_false, if_true]
    simp [URow.ce, hts, hra, hrb]
  show (sched D 2 base [URow.ce 1 a, URow.ce 0 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

/-- one store row alone on the pass -/
theorem uPass_one (ids : List Nat) (base : M CV) (r : URow) : uPass ids base [] [r] = r.g base := by
  rw [uPass_rows]
  have hc1 : uCes [r] = [URow.ce 0 r] := rfl
  have ho : order [URow.ce 0 r] = [URow.ce 0 r] := by simp [order]
  rw [hc1, ho, LayerMap.charPass_one _ _ _ _ r.layer (by simp [URow.ce])]
  cases hc : r.cda
  · have h1 : [URow.ce 0 r].filter (cdaU [r]) = [] := by simp [cdaU, uRowOf, URow.ce, hc]
    have h2 : [URow.ce 0 r].filter (fun e => !cdaU [r] e) = [URow.ce 0 r] := by simp [cdaU, uRowOf, URow.ce, hc]
    rw [h1, h2]; rfl
  · have h1 : [URow.ce 0 r].filter (cdaU [r]) = [URow.ce 0 r] := by simp [cdaU, uRowOf, URow.ce, hc]
    have h2 : [URow.ce 0 r].filter (fun e => !cdaU [r] e) = [] := by simp [cdaU, uRowOf, URow.ce, hc]
    rw [h1, h2]; rfl

/-- with no own effects anywhere in the game, the one pass is the general pass over the store rows -/
theorem uNow_store (tb : Nat → TyV) (g : Game) (o : GO) (ho : uOwn g o = []) :
    uNow tb g o = uPass (objIds g) (uBase tb g o) [] (uRows g) := by unfold uNow; rw [ho]

theorem uBase_self (tb : Nat → TyV) (g : Game) (o : GO) : uBase tb g o o.p.id = cvOf tb g o := by simp [uBase]

/-- two fixed-target non-CDA rows of one layer in store order, non-decreasing timestamps, same source kind
(613.7n key): applied in store order -/
theorem uPass_fixed_two (ids : List Nat) (base : M CV) (a b : URow) (hl : a.layer = b.layer)
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts ≤ b.ts) (hr : a.res = b.res) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive base) (hbl : ∀ m, b.alive m = b.alive base) :
    uPass ids base [] [a, b] = b.g (a.g base) := by
  rw [uPass_rows, uCes_two, LayerMap.order_two _ _ (by simp [before, URow.ce, hl, hr]; omega)]
  rw [LayerMap.charPass_one _ _ _ _ a.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [URow.ce, hl])]
  have h1 : [URow.ce 0 a, URow.ce 1 b].filter (cdaU [a, b]) = [] := by simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  have h2 : [URow.ce 0 a, URow.ce 1 b].filter (fun e => !cdaU [a, b] e) = [URow.ce 0 a, URow.ce 1 b] := by
    simp [cdaU, uRowOf_0, uRowOf_1, ha, hb]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  have dz : ∀ m o, LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) m (URow.ce 0 a) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_0, URow.hits, hta, hal]
  have dz1 : ∀ m o, LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) m (URow.ce 1 b) o = false := by
    intro m o; simp [LayerPass.depA, depU, uRowOf_1, URow.hits, htb, hbl]
  generalize hD : LayerPass.depA (depU ids [a, b]) (cdaU [a, b]) = D
  rw [hD] at dz dz1
  have bt : better D base [URow.ce 0 a, URow.ce 1 b] (URow.ce 0 a) (URow.ce 1 b) = true := by
    simp only [better, depRank, ready, List.any_cons, List.any_nil, dz, dz1, Bool.and_false, Bool.or_false, Bool.not_false, if_true]
    simp [URow.ce, hts, hr]
  show (sched D 2 base [URow.ce 0 a, URow.ce 1 b]).1 = _
  simp only [sched, takeBest, bt, ite_true]
  rfl

end CR.UNow
