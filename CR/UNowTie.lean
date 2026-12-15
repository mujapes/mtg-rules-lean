import CR.LayerType
/-!
# 613.7 keys on the ONE pass with everything present (own effects of every object, every store row)

`UNow.uEs own rs` is the list the pass schedules: per layer, own effects and store rows in 613.7 order. The
theorems here are stated for ANY game: no hypothesis on the store or on own effects.
-/
namespace CR.UNowTie
open CR CR.Gm CR.UNow CR.LayerMap

/-- THEOREM (613.7n on the pass, general): in any game, for the object read, in every layer's 613.7 list of the
pass, a store row from a resolving spell or ability (`res`) is never placed before a store row from a static
ability with the same timestamp, whatever other rows and own effects are present -/
theorem static_before_res (g : Game) (o : GO) (r : Nat) (a b : URow) (ka kb : Nat)
    (hab : [URow.ce kb b, URow.ce ka a].Sublist (order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r))))
    (hl : a.layer = b.layer) (ht : a.ts = b.ts) (hra : a.res = false) (hrb : b.res = true) : False :=
  tie_apnap_order _ (URow.ce ka a) (URow.ce kb b) hab (by simp [URow.ce, hl]) (by simp [URow.ce, ht])
    (by simp [URow.ce, hra, hrb])

/-- THEOREM (613.7 on the pass, general): in any game a store row with an earlier timestamp is never placed after
one of the same layer with a later timestamp in the pass's 613.7 list -/
theorem earlier_ts_first (g : Game) (o : GO) (r : Nat) (a b : URow) (ka kb : Nat)
    (hab : [URow.ce kb b, URow.ce ka a].Sublist (order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r))))
    (hl : a.layer = b.layer) (ht : a.ts < b.ts) : False := by
  have := (order_sorted _).sublist hab
  simp [List.pairwise_cons, before, URow.ce, hl] at this
  omega

/-- the pass's input for layer r is exactly that layer's 613.7 list (613.1: layers in rank order) -/
theorem uEs_filter (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∈ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = order ((own ++ uCes rs).filter (·.layer.rank == r)) := by
  rw [filter_flatMap_range _ _ r hr]


theorem own_mem (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    ∃ x b e0, e0 ∈ uOwnOf g x ∧ e = mark b (lift x.p.id e0) := by
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact ⟨o, true, e0, h0, rfl⟩
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact ⟨x, false, e0, h0, rfl⟩

/-- every effect of the pass in a layer after 5 keeps every object's colour -/
theorem late_keeps_col (g : Game) (o : GO) (e : CEff (M CV)) (he : e ∈ uOwn g o ++ uCes (uRows g))
    (hr : 6 ≤ e.layer.rank) (m : M CV) (i : Nat) : (e.f m i).col = (m i).col := by
  rcases List.mem_append.1 he with h | h
  · obtain ⟨x, b, e0, h0, rfl⟩ := own_mem g o e h
    simp only [mark, lift] at hr ⊢
    split
    · rcases own_cases g x e0 h0 with ⟨e1, rfl⟩ | ⟨w, _, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;>
        simp_all [onF, Layer.rank]
    · rfl
  · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ _ h
    simp only [URow.ce] at hr ⊢
    have hm : r ∈ uRows g := List.mem_of_getElem? hk
    simp only [URow.g]; split
    · rcases uRows_kinds g r hm with ⟨t, _, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
      · simp [uTr, Layer.rank] at hr
      · rcases uC_form g r h1 (m i) with e | ⟨v, e⟩ <;> rw [e]
      · obtain ⟨s, l, e⟩ := uX_form g r h1 (m i); rw [e]
      · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 (m i)
        have : r.layer = .color := by
          simp only [List.mem_filterMap] at h1; obtain ⟨l, _, hl⟩ := h1
          unfold uN at hl; split at hl <;> (try split at hl) <;> simp at hl <;> (try (obtain ⟨_, rfl⟩ := hl; rfl)) <;> (try (rw [← hl.2]))
        rw [this] at hr; simp [Layer.rank] at hr
      · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 (m i); rw [e]
      · obtain ⟨l, e⟩ := uP_form g r h1 (m i); rw [e]
      · obtain ⟨a, b, x, e⟩ := uA_form g r h1 (m i); rw [e]
    · rfl

/-- THEOREM (613.1e on the pass, general: any own effects, any store rows): an object's colour is the colour after
the pass's layers 1-5 (layer 5 applied to the layer-4 result); layers 6-7 never change it -/
theorem col_layer5 (g : Game) (s : SB.Perm) :
    colNow g s = (((List.range' 1 5).foldl (LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g))
      (uEs (uOwn g (goOf g s)) (uRows g))) (uBase g.tbase g (goOf g s))) s.id).col := by
  unfold colNow uNow uPass LayerPass.charPass
  rw [show List.range' 1 10 = List.range' 1 5 ++ [6, 7, 8, 9, 10] from rfl, List.foldl_append]
  generalize (List.range' 1 5).foldl _ _ = c0
  have step : ∀ c (r : Nat), 6 ≤ r → ((LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g))
      (uEs (uOwn g (goOf g s)) (uRows g)) c r) s.id).col = (c s.id).col := by
    intro c r hr
    have keep : ∀ L : List (CEff (M CV)), (∀ e ∈ L, e ∈ uEs (uOwn g (goOf g s)) (uRows g) ∧ e.layer.rank = r) →
        ∀ e ∈ L, ∀ x : M CV, (fun m : M CV => (m s.id).col) (e.f x) = (fun m : M CV => (m s.id).col) x := by
      intro L hL e he x
      obtain ⟨h1, h2⟩ := hL e he
      exact late_keeps_col g _ e (mem_uEs _ _ e h1) (by omega) x s.id
    unfold LayerPass.stepL
    rw [PassSim.grp_pres (fun m : M CV => (m s.id).col) _ _ _ (keep _ (fun e he => by
          simp only [List.mem_filter] at he; exact ⟨he.1.1, by simpa using he.1.2⟩)),
        PassSim.grp_pres (fun m : M CV => (m s.id).col) _ _ _ (keep _ (fun e he => by
          simp only [List.mem_filter] at he; exact ⟨he.1.1, by simpa using he.1.2⟩))]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [step _ 10 (by omega), step _ 9 (by omega), step _ 8 (by omega), step _ 7 (by omega), step _ 6 (by omega)]


/-- the layer-r0 step of the pass, from ANY earlier state c: on o's value the field `get` becomes o's own
layer-r0 effects folded in 613.7 order (general form of Game.view_marked's layer step) -/
theorem stepL_view {β : Type} (g : Game) (o : GO) (r0 : Nat) (get : CV → β) (put : CV → β → CV)
    (gp : ∀ c v, get (put c v) = v)
    (hrow : ∀ r ∈ uRows g, r.layer.rank = r0 → ∀ c, get (r.f c) = get c)
    (hloc : ∀ e ∈ uOwnOf g o, ∀ c c', get c = get c' → get (e.f c) = get (e.f c'))
    (hr0 : r0 ∈ List.range' 1 10) (c : M CV) :
    get (LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uEs (uOwn g o) (uRows g)) c r0 o.p.id) =
      (order ((uOwnOf g o).filter (·.layer.rank == r0))).foldl (fun v e => phiF get put e v) (get (c o.p.id)) := by
  let i := o.p.id
  let P : M CV → β := fun m => get (m i)
  let X := (uOwnOf g o).filter (·.layer.rank == r0)
  have rowK : ∀ e ∈ uCes (uRows g), e.layer.rank = r0 → ∀ m, P (e.f m) = P m := by
    intro e he hr m; obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e he
    show get (URow.g r m i) = get (m i); simp only [URow.g]; split
    · exact hrow r (List.mem_of_getElem? hk) hr _
    · rfl
  have othK : ∀ x : GO, x.p.id ≠ o.p.id → ∀ (e0 : CEff CV) b m, P ((mark b (lift x.p.id e0)).f m) = P m := by
    intro x hx e0 b m; show get ((lift x.p.id e0).f m i) = get (m i)
    simp only [lift]; split
    · rename_i h; simp at h; exact absurd h.symm hx
    · rfl
  have ownF : ∀ e0 ∈ uOwnOf g o, ∀ m, P ((mark true (lift o.p.id e0)).f m) = phiF get put e0 (P m) := by
    intro e0 h0 m; show get ((lift o.p.id e0).f m o.p.id) = _
    simp only [lift, beq_self_eq_true, ite_true, phiF]
    exact hloc e0 h0 _ _ (by rw [gp])
  have ownPos : ∀ e ∈ uOwn g o, e.pos < rowKey := by
    intro e he; rcases mem_uOwn g o e he with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, h0, rfl⟩
    · exact own_pos g o e0 h0
    · exact own_pos g x e0 h0
  unfold LayerPass.stepL
  rw [filter_flatMap_range _ _ r0 hr0]
  show P _ = _
  generalize hL : order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r0)) = L
  have rkL : ∀ e ∈ L, e.layer.rank = r0 := by
    intro e he; rw [← hL] at he; have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2; simpa using this
  have memL : ∀ e ∈ L, e ∈ uOwn g o ∨ e ∈ uCes (uRows g) := by
    intro e he; rw [← hL] at he
    exact List.mem_append.1 (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1
  have rowKe : ∀ e ∈ L, e ∈ uCes (uRows g) → ∀ m, P (e.f m) = P m := fun e he h m => rowK e h (rkL e he) m
  have cdaOwn : ∀ e ∈ uOwn g o, cdaU (uRows g) e = false := by
    intro e he; simp [cdaU, uRowOf_own _ e (ownPos e he)]
  -- the CDA group holds rows only
  have g1 : P (LayerPass.grp (LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g))) c (L.filter (cdaU (uRows g)))) = P c := by
    apply PassSim.grp_pres; intro e he m
    have h2 := List.mem_filter.1 he
    rcases memL e h2.1 with h | h
    · rw [cdaOwn e h] at h2; cases h2.2
    · exact rowK e h (rkL e h2.1) m
  let mt : CEff CV → CEff (M CV) := fun e => mark true (lift o.p.id e)
  have oddOwn : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → (e.ap % 2 == 1) = true → ∃ e0 ∈ uOwnOf g o, e = mt e0 := by
    intro e he hodd
    rcases List.mem_append.1 he with h | h
    · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, _, rfl⟩
      · exact ⟨e0, h0, rfl⟩
      · simp [mark, lift] at hodd
    · obtain ⟨k, r, _, rfl⟩ := mem_uCes _ e h
      simp only [URow.ce] at hodd; split at hodd <;> simp at hodd
  have evenK : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → e.layer.rank = r0 → (e.ap % 2 == 1) = false → ∀ m, P (e.f m) = P m := by
    intro e he hrk hev m
    rcases List.mem_append.1 he with h | h
    · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, hx, e0, _, rfl⟩
      · simp [mark, lift] at hev
      · exact othK x hx e0 false m
    · exact rowK e h hrk m
  have memY : ∀ e ∈ L, e ∈ uOwn g o ++ uCes (uRows g) := by
    intro e he; rw [← hL] at he; exact (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1
  let φ' : CEff (M CV) → β → β := fun e v => get (e.f (fun _ => put cv0 v) o.p.id)
  have hφ : ∀ e0, φ' (mt e0) = phiF get put e0 := by
    intro e0; funext v; simp [φ', mt, mark, lift, phiF]
  rw [PassRel.grp_rel P _ (fun e => e.ap % 2 == 1) φ' _ _ ?r1 ?r2 ?r3 ?r4, g1]
  case r1 =>
    intro e he hrel x
    obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e (List.mem_filter.1 he).1) hrel
    rw [hφ]; exact ownF e0 h0 x
  case r2 =>
    intro e he hrel x; exact evenK e (memY e (List.mem_filter.1 he).1) (rkL e (List.mem_filter.1 he).1) hrel x
  case r3 =>
    intro e he hrel x o'
    obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e (List.mem_filter.1 he).1) hrel
    have hp : (mt e0).pos < rowKey := own_pos g o e0 h0
    simp [LayerPass.depA, depU, uRowOf_own _ _ hp]
  case r4 =>
    have srt : L.Pairwise (fun a b => before a b = true) := by rw [← hL]; exact order_sorted _
    have rk : ∀ e ∈ L, e.layer.rank = r0 := by
      intro e he; rw [← hL] at he; have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2; simpa using this
    have s2 := (srt.filter (fun x => !cdaU (uRows g) x)).filter (fun e => e.ap % 2 == 1)
    apply s2.imp_of_mem; intro a b ha hb hab
    have ra := rk a (List.mem_filter.1 (List.mem_filter.1 ha).1).1
    have rb := rk b (List.mem_filter.1 (List.mem_filter.1 hb).1).1
    simp [before, ra, rb] at hab; omega
  -- the marked effects of the layer are o's own layer-r0 effects, in 613.7 order
  have fl : (L.filter (fun x => !cdaU (uRows g) x)).filter (fun e => e.ap % 2 == 1) = L.filter (fun e => e.ap % 2 == 1) := by
    rw [List.filter_filter]; apply List.filter_congr; intro e he
    cases hr : (e.ap % 2 == 1)
    · simp
    · obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e he) hr
      have hp : (mt e0).pos < rowKey := by simpa [mt, mark, lift] using own_pos g o e0 h0
      simp [cdaU, uRowOf_own _ _ hp]
  have fY : ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r0)).filter (fun e => e.ap % 2 == 1) = X.map mt := by
    rw [List.filter_filter]
    unfold uOwn; rw [List.filter_append, List.filter_append]
    have hA : ((uOwnOf g o).map (fun e => mark true (lift o.p.id e))).filter (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = X.map mt := by
      rw [List.filter_map]; congr 1; apply List.filter_congr; intro e _; simp [mark, lift] <;> omega
    have hB : ((g.objs.filter (·.p.id != o.p.id)).flatMap fun x => (uOwnOf g x).map (fun e => mark false (lift x.p.id e))).filter
        (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = [] := by
      apply List.filter_eq_nil_iff.2; intro e he
      obtain ⟨x, _, h⟩ := List.mem_flatMap.1 he; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 h
      simp [mark, lift] <;> omega
    have hC : (uCes (uRows g)).filter (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = [] := by
      apply List.filter_eq_nil_iff.2; intro e he
      obtain ⟨k, r, _, rfl⟩ := mem_uCes _ e he
      simp only [URow.ce]; split <;> simp
    rw [hA, hB, hC]; simp
  rw [fl, ← hL, SortFilter.filter_order, fY, order_mark, List.foldl_map]
  congr 1; funext v e; rw [hφ]


theorem rank_le6 (g : Game) (o : GO) (e : CEff (M CV)) (he : e ∈ uOwn g o ++ uCes (uRows g)) : e.layer.rank ≤ 6 := by
  rcases List.mem_append.1 he with h | h
  · obtain ⟨x, b, e0, h0, rfl⟩ := own_mem g o e h
    simp only [mark, lift]
    rcases own_cases g x e0 h0 with ⟨e1, rfl⟩ | ⟨w, _, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;> simp [onF, Layer.rank]
  · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ _ h
    simp only [URow.ce]
    rcases uRows_kinds g r (List.mem_of_getElem? hk) with ⟨t, _, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1 <;>
      first
      | (simp [uTr, Layer.rank]; done)
      | (simp only [List.mem_filterMap] at h1; obtain ⟨l, _, hl⟩ := h1
         first
         | (unfold uC at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank]) | (simp at hl)))
         | (unfold uX at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank]) | (simp at hl)))
         | (unfold uN at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank]) | (simp at hl)))
         | (unfold uP at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank]) | (simp at hl)))
         | (unfold uA at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank]) | (simp at hl))))


/-- a layer after 6 has no effect in the pass -/
theorem stepL_late (g : Game) (o : GO) (c : M CV) (r : Nat) (hr : 7 ≤ r) :
    LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uEs (uOwn g o) (uRows g)) c r = c := by
  have hn : (uEs (uOwn g o) (uRows g)).filter (·.layer.rank == r) = [] := by
    apply List.filter_eq_nil_iff.2; intro e he
    have := rank_le6 g o e (mem_uEs _ _ e he); simp; omega
  unfold LayerPass.stepL; simp only [hn, List.filter_nil]; rfl

/-- the pass's value of o after layers 1-5 (copy, control, TEXT, types, colour): the text stage's result -/
def st5 (g : Game) (o : GO) : M CV :=
  (List.range' 1 5).foldl (LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uEs (uOwn g o) (uRows g)))
    (uBase g.tbase g o)

/-- THEOREM (612 + 613.1c + 613.1f, any text rows, any own text change): with no rank-12 store rows, the keyword
parameters of o are its parameters AFTER THE TEXT STAGE (layer 3 rewrites printed / copied parameters) with o's
own layer-6 keyword-parameter effects applied in 613.7 order -/
theorem kwP6_text (g : Game) (o : GO) (h : lsAllP g = []) :
    kwP6 g o = (chars (st5 g o o.p.id).kwp (kwPEffsOf g o)).filter
      (fun k => !(keywordBanMask g o.p.id).testBit k.1) := by
  have h12 := uP_nil g h
  unfold kwP6 uNow uPass LayerPass.charPass
  rw [show List.range' 1 10 = List.range' 1 5 ++ [6, 7, 8, 9, 10] from rfl, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [stepL_late g o _ 10 (by omega), stepL_late g o _ 9 (by omega), stepL_late g o _ 8 (by omega),
    stepL_late g o _ 7 (by omega)]
  have v := stepL_view g o 6 (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl)
    (by intro r hr hr6 c; rcases (rows_keep g r hr c).2.2.2 with h1 | h1 | h1
        · rw [h12] at h1; cases h1
        · exfalso
          simp only [List.mem_filterMap] at h1; obtain ⟨l, _, hl⟩ := h1
          unfold uX at hl; split at hl <;> (try split at hl) <;> (first | (cases hl; simp [Layer.rank] at hr6) | (simp at hl))
        · exact h1)
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, txK, hcc])
    (by simp) (st5 g o)
  unfold st5 at v
  rw [v, own_rank]
  simp only [ite_true, show ¬ (6 = 2) from by omega, show ¬ (6 = 3) from by omega, show ¬ (6 = 5) from by omega,
    ite_false, List.nil_append]
  rw [fold_two' _ _ _ _ _ (by intro e he w; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he; rfl)]
  rw [order_onF _ _ _ _ (kwp_ok g o), fold_onF (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl) .ability]
  rfl


theorem uOwnOf_kw_filter (g : Game) (k : List KE) (x : GO) (r : Nat) (hr : r ≠ 6) :
    (uOwnOf { g with kweffs := k } x).filter (·.layer.rank == r) = (uOwnOf g x).filter (·.layer.rank == r) := by
  rw [own_rank, own_rank]; simp only [hr, ite_false, List.append_nil]; rfl

theorem uOwn_kw_filter (g : Game) (k : List KE) (o : GO) (r : Nat) (hr : r ≠ 6) :
    (uOwn { g with kweffs := k } o).filter (·.layer.rank == r) = (uOwn g o).filter (·.layer.rank == r) := by
  have hm : ∀ (b : Bool) (x : GO) (l : List (CEff CV)),
      (l.map fun e => mark b (lift x.p.id e)).filter (·.layer.rank == r) =
        (l.filter (·.layer.rank == r)).map fun e => mark b (lift x.p.id e) := by
    intro b x l; rw [List.filter_map]; rfl
  unfold uOwn; rw [List.filter_append, List.filter_append, hm, hm, uOwnOf_kw_filter g k o r hr]
  congr 1
  simp only [List.filter_flatMap]
  show List.flatMap _ (g.objs.filter _) = List.flatMap _ (g.objs.filter _)
  congr 1; funext x; rw [hm, hm, uOwnOf_kw_filter g k x r hr]

theorem foldl_congr' {α β : Type} (f f' : α → β → α) (c : α) : ∀ (l : List β), (∀ r ∈ l, ∀ c, f c r = f' c r) →
    l.foldl f c = l.foldl f' c := by
  intro l; induction l generalizing c with
  | nil => intro _; rfl
  | cons r t ih => intro h; simp only [List.foldl_cons]; rw [h r (List.mem_cons_self ..) c]; exact ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- the text stage does not read layer-6 keyword effects -/
theorem st5_kweffs (g : Game) (k : List KE) (o : GO) : st5 { g with kweffs := k } o = st5 g o := by
  unfold st5
  have hs : ∀ r ∈ List.range' 1 5, ∀ c,
      LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uEs (uOwn { g with kweffs := k } o) (uRows g)) c r =
      LayerPass.stepL (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uEs (uOwn g o) (uRows g)) c r := by
    intro r hr c
    have hr' : r ∈ List.range' 1 10 := by simp at hr ⊢; omega
    have h6 : r ≠ 6 := by simp at hr; omega
    unfold LayerPass.stepL
    rw [filter_flatMap_range _ _ r hr', filter_flatMap_range _ _ r hr', List.filter_append, List.filter_append,
      uOwn_kw_filter g k o r h6]
  exact foldl_congr' _ _ _ _ hs

end CR.UNowTie
