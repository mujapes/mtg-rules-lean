import CR.LayerType
import CR.PassRel
import CR.SortFilter
/-!
# Readers out of the one pass: one characteristic of one object (core item 1, increment C)

`view_marked`: the value of one field of the read object o after the ONE pass, when no store row touches that
field, is o's start value with o's own effects of that field's layer folded in 613.7 order: everything else in
the shared pass (other objects, other characteristics, every other layer, dependency scheduling of rows) leaves
it alone. Every per-characteristic reader of the old engine is recovered from this (bridges).
-/
namespace CR.UNow
open CR CR.Gm CR.LayerMap

theorem fold_one {β : Type} (step : β → Nat → β) (P : β → γ) (k : Nat) (F : γ → γ)
    (hk : ∀ c, P (step c k) = F (P c)) (hs : ∀ c r, r ≠ k → P (step c r) = P c) :
    ∀ (l : List Nat) (c : β), l.Nodup → k ∈ l → P (l.foldl step c) = F (P c)
  | [], _, _, h => absurd h (List.not_mem_nil)
  | a :: t, c, hn, h => by
    rw [List.foldl_cons]; rw [List.nodup_cons] at hn
    by_cases ha : a = k
    · subst ha
      have : ∀ (l : List Nat) (c : β), a ∉ l → P (l.foldl step c) = P c := by
        intro l; induction l with
        | nil => intro c _; rfl
        | cons b u ih => intro c hb; simp only [List.mem_cons, not_or] at hb; rw [List.foldl_cons, ih _ hb.2, hs c b (Ne.symm hb.1)]
      rw [this t _ hn.1, hk]
    · have hkt : k ∈ t := List.mem_of_ne_of_mem (fun e => ha e.symm) h
      rw [fold_one step P k F hk hs t _ hn.2 hkt, hs c a ha]

theorem own_pos (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) : e.pos < rowKey := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  all_goals simp [onF, rowKey]; try omega

theorem uRowOf_own (rs : List URow) (e : CEff (M CV)) (h : e.pos < rowKey) : uRowOf rs e = none := by
  simp [uRowOf]; omega


variable {β : Type}

/-- what an own effect does to one field, as a function of that field -/
def phiF (get : CV → β) (put : CV → β → CV) (e : CEff CV) (v : β) : β := get (e.f (put cv0 v))

theorem order_mark (i : Nat) (X : List (CEff CV)) :
    order (X.map (fun e => mark true (lift i e))) = (order X).map (fun e => mark true (lift i e)) := by
  have e1 : ∀ a b : Nat, decide (2 * a + 1 < 2 * b + 1) = decide (a < b) := by intro a b; simp only [decide_eq_decide]; omega
  have e2 : ∀ a b : Nat, (2 * a + 1 == 2 * b + 1) = (a == b) := by
    intro a b; by_cases h : a = b
    · subst h; simp
    · have h3 : (2 * a + 1 == 2 * b + 1) = false := by simp; omega
      have h4 : (a == b) = false := by simp [h]
      rw [h3, h4]
  unfold order; rw [List.map_mergeSort]; intro a _ b _
  simp only [before, mark, lift, ite_true, e1, e2]

theorem mem_uOwn (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    (∃ e0 ∈ uOwnOf g o, e = mark true (lift o.p.id e0)) ∨
    (∃ x ∈ g.objs, x.p.id ≠ o.p.id ∧ ∃ e0 ∈ uOwnOf g x, e = mark false (lift x.p.id e0)) := by
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact Or.inl ⟨e0, h0, rfl⟩
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 hx); exact Or.inr ⟨x, this.1, by simpa using this.2, e0, h0, rfl⟩

/-- THEOREM (one field of the read object out of the one pass): no store row touches the field, o's own
effects outside layer r0 do not touch it, and o's own effects read only the field: then the field after the WHOLE
pass is o's start value with o's own layer-r0 effects folded in 613.7 order -/
theorem view_marked (tb : Nat → TyV) (g : Game) (o : GO) (r0 : Nat) (get : CV → β) (put : CV → β → CV)
    (gp : ∀ c v, get (put c v) = v)
    (hrow : ∀ r ∈ uRows g, ∀ c, get (r.f c) = get c)
    (hoth : ∀ e ∈ uOwnOf g o, e.layer.rank ≠ r0 → ∀ c, get (e.f c) = get c)
    (hloc : ∀ e ∈ uOwnOf g o, ∀ c c', get c = get c' → get (e.f c) = get (e.f c'))
    (hr0 : r0 ∈ List.range' 1 10) :
    get (uNow tb g o o.p.id) =
      (order ((uOwnOf g o).filter (·.layer.rank == r0))).foldl (fun v e => phiF get put e v) (get (cvOf tb g o)) := by
  let i := o.p.id
  let P : M CV → β := fun m => get (m i)
  let X := (uOwnOf g o).filter (·.layer.rank == r0)
  have hP0 : P (uBase tb g o) = get (cvOf tb g o) := by simp [P, uBase, i]
  -- every effect of the pass outside layer r0, and every non-own effect, keeps P
  have rowK : ∀ e ∈ uCes (uRows g), ∀ m, P (e.f m) = P m := by
    intro e he m; obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e he
    show get (URow.g r m i) = get (m i); simp only [URow.g]; split
    · exact hrow r (List.mem_of_getElem? hk) _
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
  have keep : ∀ e ∈ uEs (uOwn g o) (uRows g), e.layer.rank ≠ r0 → ∀ m, P (e.f m) = P m := by
    intro e he hr m
    rcases List.mem_append.1 (mem_uEs _ _ e he) with h1 | h1
    · rcases mem_uOwn g o e h1 with ⟨e0, h0, rfl⟩ | ⟨x, _, hx, e0, _, rfl⟩
      · show get ((lift o.p.id e0).f m o.p.id) = _
        simp only [lift, beq_self_eq_true, ite_true]; exact hoth e0 h0 hr _
      · exact othK x hx e0 false m
    · exact rowK e h1 m
  have ownPos : ∀ e ∈ uOwn g o, e.pos < rowKey := by
    intro e he; rcases mem_uOwn g o e he with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, h0, rfl⟩
    · exact own_pos g o e0 h0
    · exact own_pos g x e0 h0
  unfold uNow uPass LayerPass.charPass
  show P _ = _
  rw [← hP0]
  apply fold_one _ P r0 (fun v => (order X).foldl (fun v e => phiF get put e v) v)
  · -- layer r0
    intro c
    unfold LayerPass.stepL
    simp only []
    rw [filter_flatMap_range _ _ r0 hr0]
    generalize hL : order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r0)) = L
    have memL : ∀ e ∈ L, e ∈ uOwn g o ∨ e ∈ uCes (uRows g) := by
      intro e he; rw [← hL] at he
      exact List.mem_append.1 (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1
    have rowKe : ∀ e ∈ L, e ∈ uCes (uRows g) → ∀ m, P (e.f m) = P m := fun e _ h m => rowK e h m
    have cdaOwn : ∀ e ∈ uOwn g o, cdaU (uRows g) e = false := by
      intro e he; simp [cdaU, uRowOf_own _ e (ownPos e he)]
    -- the CDA group holds rows only
    have g1 : P (LayerPass.grp (LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g))) c (L.filter (cdaU (uRows g)))) = P c := by
      apply PassSim.grp_pres; intro e he m
      have h2 := List.mem_filter.1 he
      rcases memL e h2.1 with h | h
      · rw [cdaOwn e h] at h2; cases h2.2
      · exact rowK e h m
    let mt : CEff CV → CEff (M CV) := fun e => mark true (lift o.p.id e)
    have oddOwn : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → (e.ap % 2 == 1) = true → ∃ e0 ∈ uOwnOf g o, e = mt e0 := by
      intro e he hodd
      rcases List.mem_append.1 he with h | h
      · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, _, rfl⟩
        · exact ⟨e0, h0, rfl⟩
        · simp [mark, lift] at hodd
      · obtain ⟨k, r, _, rfl⟩ := mem_uCes _ e h
        simp only [URow.ce] at hodd; split at hodd <;> simp at hodd
    have evenK : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → (e.ap % 2 == 1) = false → ∀ m, P (e.f m) = P m := by
      intro e he hev m
      rcases List.mem_append.1 he with h | h
      · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, hx, e0, _, rfl⟩
        · simp [mark, lift] at hev
        · exact othK x hx e0 false m
      · exact rowK e h m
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
      intro e he hrel x; exact evenK e (memY e (List.mem_filter.1 he).1) hrel x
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
  · intro c r hr
    unfold LayerPass.stepL; simp only []
    have kr : ∀ e ∈ (uEs (uOwn g o) (uRows g)).filter (·.layer.rank == r), ∀ m, P (e.f m) = P m :=
      fun e he m => keep e (List.mem_filter.1 he).1 (by have := (List.mem_filter.1 he).2; simp at this; omega) m
    rw [PassSim.grp_pres P _ _ _ (fun e he => kr e (List.mem_filter.1 he).1), PassSim.grp_pres P _ _ _ (fun e he => kr e (List.mem_filter.1 he).1)]
  · exact List.nodup_range' ..
  · exact hr0

/-! ## Which field each store row and each own effect changes -/

theorem uC_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) : ∀ c, r.f c = c ∨ ∃ v, r.f c = { c with ctrl := v } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; intro c; simp only; split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · cases h
  · cases h

theorem uX_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uX g)) : ∀ c, ∃ s, r.f c = { c with txt := s } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uX at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem uN_form (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (r : URow)
    (h : r ∈ (g.ext lsTag).filterMap (uN g rk L get put)) : ∀ c, ∃ v, r.f c = put c v := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uN at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem uP_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uP g)) : ∀ c, ∃ l, r.f c = { c with kwp := l } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uP at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem uA_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uA g)) :
    ∀ c, ∃ a b x, r.f c = { c with abP := a, abG := b, abX := x } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uA at h; split at h
  · split at h
    · cases h; intro c; simp only [abF]; split
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · cases h
  · cases h

/-- the rows of the store, by kind -/
theorem uRows_kinds (g : Game) (r : URow) (h : r ∈ uRows g) :
    (∃ t, r = uTr t) ∨ r ∈ (g.ext lsTag).filterMap (uC g) ∨ r ∈ (g.ext lsTag).filterMap (uX g) ∨
    r ∈ (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ∨
    r ∈ (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ∨
    r ∈ (g.ext lsTag).filterMap (uP g) ∨ r ∈ (g.ext lsTag).filterMap (uA g) := by
  unfold uRows at h; simp only [List.mem_append] at h
  rcases h with h | (((((h | h) | h) | h) | h) | h)
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 h; exact Or.inl ⟨t, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- the same live lines decode as rows of the old per-characteristic readers and of the one pass -/
theorem uN_nil (g : Game) (rk : Nat) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (h : lsAll g rk L = []) :
    (g.ext lsTag).filterMap (uN g rk L get put) = [] := by
  unfold lsAll at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowN at this; unfold uN
  split <;> split at this <;> simp_all

theorem uC_nil (g : Game) (h : lsAllC g = []) : (g.ext lsTag).filterMap (uC g) = [] := by
  unfold lsAllC at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowC at this; unfold uC
  split <;> split at this <;> simp_all

theorem uP_nil (g : Game) (h : lsAllP g = []) : (g.ext lsTag).filterMap (uP g) = [] := by
  unfold lsAllP at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowP at this; unfold uP
  split <;> split at this <;> simp_all

theorem filt_map_layer {β : Type} (r : Nat) (L : Layer) (l : List β) (f : β → CEff CV) (hf : ∀ b, (f b).layer = L) :
    (l.map f).filter (·.layer.rank == r) = if r = L.rank then l.map f else [] := by
  split
  · rename_i h; apply List.filter_eq_self.2; intro e he; obtain ⟨b, _, rfl⟩ := List.mem_map.1 he; simp [hf, h]
  · rename_i h; apply List.filter_eq_nil_iff.2; intro e he; obtain ⟨b, _, rfl⟩ := List.mem_map.1 he; simp [hf]; omega

/-- o's own effects by layer -/
theorem own_rank (g : Game) (x : GO) (r : Nat) : (uOwnOf g x).filter (·.layer.rank == r) =
    (if r = 2 then (ctlEffs g x).map (onF .control (·.ctrl) fun c v => { c with ctrl := v }) else []) ++
    (if r = 3 then (g.txt.filter (·.1 == x.p.id)).map (fun e => (⟨.text, 0, 0, 0, fun c => { c with txt := c.txt ++ [e.2] }⟩ : CEff CV)) else []) ++
    (if r = 5 then (colEffs g x.p).map (onF .color (·.col) fun c v => { c with col := v }) else []) ++
    (if r = 6 then (desEff x ++ kwEffsOf g x).map (onF .ability (·.kw) fun c v => { c with kw := v }) else []) ++
    (if r = 6 then (kwPEffsOf g x).map (onF .ability (·.kwp) fun c v => { c with kwp := v }) else []) := by
  unfold uOwnOf; simp only [List.filter_append]
  rw [filt_map_layer r .control _ _ (fun _ => rfl), filt_map_layer r .text _ _ (fun _ => rfl),
    filt_map_layer r .color _ _ (fun _ => rfl), filt_map_layer r .ability _ _ (fun _ => rfl),
    filt_map_layer r .ability _ _ (fun _ => rfl)]
  rfl

theorem own_cases (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) :
    (∃ e0, e = onF .control (·.ctrl) (fun c v => { c with ctrl := v }) e0) ∨
    (∃ w : Nat × Nat × Nat, e = ⟨.text, 0, 0, 0, fun c => { c with txt := c.txt ++ [w] }⟩) ∨
    (∃ e0, e = onF .color (·.col) (fun c v => { c with col := v }) e0) ∨
    (∃ e0, e = onF .ability (·.kw) (fun c v => { c with kw := v }) e0) ∨
    (∃ e0, e = onF .ability (·.kwp) (fun c v => { c with kwp := v }) e0) := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨w, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  · exact Or.inl ⟨e0, rfl⟩
  · exact Or.inr (Or.inl ⟨w.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, rfl⟩)))

/-- onF keeps the 613.7 order of effects already in its layer with small text positions -/
theorem order_onF {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (X : List (CEff β))
    (h : ∀ e ∈ X, e.layer = L ∧ e.pos < rowKey) : order (X.map (onF L get put)) = (order X).map (onF L get put) := by
  unfold order; rw [List.map_mergeSort]; intro a ha b hb
  obtain ⟨h1, h2⟩ := h a ha; obtain ⟨h3, h4⟩ := h b hb
  have e1 : min a.pos (rowKey - 1) = a.pos := by omega
  have e2 : min b.pos (rowKey - 1) = b.pos := by omega
  simp only [before, onF, e1, e2, h1, h3]

theorem fold_onF {β : Type} (get : CV → β) (put : CV → β → CV) (gp : ∀ c v, get (put c v) = v) (L : Layer)
    (X : List (CEff β)) (v : β) :
    ((X.map (onF L get put)).foldl (fun v e => phiF get put e v) v) = X.foldl (fun c e => e.f c) v := by
  induction X generalizing v with
  | nil => rfl
  | cons e X ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp [phiF, onF, gp]

theorem fold_drop {β κ : Type} (φ : κ → β → β) (q : κ → Bool) :
    ∀ (l : List κ) (v : β), (∀ e ∈ l, q e = false → ∀ v, φ e v = v) → l.foldl (fun v e => φ e v) v = (l.filter q).foldl (fun v e => φ e v) v
  | [], _, _ => rfl
  | e :: l, v, h => by
    rw [List.foldl_cons]; cases hq : q e
    · rw [h e (List.mem_cons_self ..) hq, List.filter_cons_of_neg (by simp [hq])]
      exact fold_drop φ q l v (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · rw [List.filter_cons_of_pos hq, List.foldl_cons]
      exact fold_drop φ q l _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- two kinds of own effects in one layer, the second invisible in the field read: the field sees the first kind
alone, in 613.7 order -/
theorem fold_two {β : Type} (get : CV → β) (put : CV → β → CV) (A B : List (CEff CV)) (v : β)
    (hB : ∀ e ∈ B, ∀ w, phiF get put e w = w) :
    (order (A ++ B)).foldl (fun v e => phiF get put e v) v = (order A).foldl (fun v e => phiF get put e v) v := by
  classical
  let q : CEff CV → Bool := fun e => decide (e ∉ B)
  have d1 := fold_drop (phiF get put) q (order (A ++ B)) v (by
    intro e he hq; simp [q] at hq; exact hB e hq)
  have d2 := fold_drop (phiF get put) q (order A) v (by
    intro e he hq; simp [q] at hq; exact hB e hq)
  rw [d1, d2, SortFilter.filter_order, SortFilter.filter_order, List.filter_append]
  have : B.filter q = [] := List.filter_eq_nil_iff.2 (fun e he => by simp [q, he])
  rw [this, List.append_nil]

theorem fold_two' {β : Type} (get : CV → β) (put : CV → β → CV) (A B : List (CEff CV)) (v : β)
    (hA : ∀ e ∈ A, ∀ w, phiF get put e w = w) :
    (order (A ++ B)).foldl (fun v e => phiF get put e v) v = (order B).foldl (fun v e => phiF get put e v) v := by
  classical
  let q : CEff CV → Bool := fun e => decide (e ∉ A)
  have d1 := fold_drop (phiF get put) q (order (A ++ B)) v (by
    intro e he hq; simp [q] at hq; exact hA e hq)
  have d2 := fold_drop (phiF get put) q (order B) v (by
    intro e he hq; simp [q] at hq; exact hA e hq)
  rw [d1, d2, SortFilter.filter_order, SortFilter.filter_order, List.filter_append]
  have : A.filter q = [] := List.filter_eq_nil_iff.2 (fun e he => by simp [q, he])
  rw [this, List.nil_append]

theorem uC_ctl (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) (c : CV) :
    (r.f c).ctrl = c.ctrl ∨ ctlIn g (r.f c).ctrl = true := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; simp only; split
      · rename_i hc; exact Or.inr hc
      · exact Or.inl rfl
    · cases h
  · cases h

/-- the field a row changes, for the fields controller / colour / keyword bits / keyword parameters -/
theorem rows_keep (g : Game) (r : URow) (hr : r ∈ uRows g) (c : CV) :
    (r ∈ (g.ext lsTag).filterMap (uC g) ∨ (r.f c).ctrl = c.ctrl) ∧
    (r ∈ (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ∨ (r.f c).col = c.col) ∧
    (r ∈ (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ∨ (r.f c).kw = c.kw) ∧
    (r ∈ (g.ext lsTag).filterMap (uP g) ∨ (r.f c).kwp = c.kwp) := by
  rcases uRows_kinds g r hr with ⟨t, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · refine ⟨Or.inl h1, ?_, ?_, ?_⟩ <;> right <;> rcases uC_form g r h1 c with e | ⟨v, e⟩ <;> rw [e]
  · obtain ⟨s, e⟩ := uX_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e])⟩
  · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; exact ⟨Or.inr (by rw [e]), Or.inl h1, Or.inr (by rw [e]), Or.inr (by rw [e])⟩
  · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inl h1, Or.inr (by rw [e])⟩
  · obtain ⟨l, e⟩ := uP_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inl h1⟩
  · obtain ⟨a, b, x, e⟩ := uA_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e])⟩

end CR.UNow

namespace CR.Gm
open CR.SB

/-! ## THE LOOP'S LAYER READERS = PROJECTIONS OF THE ONE PASS (core item 1, increment C)
Every characteristic the loop reads is one field of `UNow.uNow g.tbase g o` at o's id: controller (layer 2),
colour (5), keyword bits and parameters (6), types (4: LayerType.tyG). The old per-characteristic passes are gone;
what they computed survives as BRIDGES (with no store row on that characteristic the reader is the old fold). -/

/-- the object a Perm-reader is asked about: the game's object with that id, wearing the record given -/
def goOfU (g : Game) (s : Perm) : GO :=
  match g.objs.find? (·.p.id == s.id) with
  | some x => { x with p := s }
  | none => { zone := .battlefield, p := s }

theorem goOfU_p (g : Game) (s : Perm) : (goOfU g s).p = s := by unfold goOfU; split <;> rfl

/-- 613.1b layer 2 NOW: the controller projection of the one pass -/
def ctlLiveU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (UNow.uNow tb g o o.p.id).ctrl
/-- 613.1f layer 6 NOW (keyword bits): the keyword projection of the one pass -/
def kw6U (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (UNow.uNow tb g o o.p.id).kw
/-- 613.1f layer 6 NOW (keyword parameters: landwalk types, protection qualities, ward costs) -/
def kwP6U (tb : Nat → TyV) (g : Game) (o : GO) : List (Nat × Nat) := (UNow.uNow tb g o o.p.id).kwp
/-- 613.1e layer 5 NOW: the colour projection of the one pass -/
def colNowU (tb : Nat → TyV) (g : Game) (s : SB.Perm) : Nat := (UNow.uNow tb g (goOfU g s) s.id).col

theorem kw6U_eq (tb : Nat → TyV) (g : Game) (o : GO) : kw6U tb g o = (UNow.uNow tb g o o.p.id).kw := rfl

open UNow in
/-- BRIDGE: with no rank-5 store rows, colNow is the old fold over the layer-1 colour -/
theorem colNowU_pre (tb : Nat → TyV) (g : Game) (s : SB.Perm) (h : lsAll g 5 .color = []) : colNowU tb g s = chars (l1 g s).color (colEffs g s) := by
  have h5 : (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) = [] := uN_nil g 5 .color _ _ h
  have hrow : ∀ r ∈ uRows g, ∀ c, (r.f c).col = c.col := by
    intro r hr c
    rcases uRows_kinds g r hr with ⟨t, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
    · rfl
    · rcases uC_form g r h1 c with e | ⟨v, e⟩ <;> rw [e]
    · obtain ⟨s, e⟩ := uX_form g r h1 c; rw [e]
    · rw [h5] at h1; cases h1
    · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; rw [e]
    · obtain ⟨l, e⟩ := uP_form g r h1 c; rw [e]
    · obtain ⟨a, b, x, e⟩ := uA_form g r h1 c; rw [e]
  have v := view_marked tb g (goOfU g s) 5 (·.col) (fun c v => { c with col := v }) (fun _ _ => rfl) hrow
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, hcc])
    (by simp)
  unfold colNowU; rw [show s.id = (goOfU g s).p.id by rw [goOfU_p], v, own_rank]
  simp only [ite_true, show ¬ (5 = 2) from by omega, show ¬ (5 = 3) from by omega, show ¬ (5 = 6) from by omega,
    ite_false, List.nil_append, List.append_nil]
  rw [order_onF _ _ _ _ (by intro e he; simp only [colEffs, List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact ⟨rfl, by simp [LayerMap.rowKey]⟩)]
  rw [List.foldl_map]
  simp only [cvOf, goOfU_p, chars]
  rw [← fold_onF (·.col) (fun c v => { c with col := v }) (fun _ _ => rfl) .color, List.foldl_map]


open UNow in
/-- BRIDGE: with no rank-2 store rows, the controller projection is the old reader -/
theorem ctlLiveU_old (tb : Nat → TyV) (g : Game) (o : GO) (h : lsAllC g = []) : ctlLiveU tb g o = ctlOld g o := by
  have h2 := uC_nil g h
  have v := view_marked tb g o 2 (·.ctrl) (fun c v => { c with ctrl := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).1 with h1 | h1
        · rw [h2] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, hcc])
    (by simp)
  unfold ctlLiveU; rw [v, own_rank]
  simp only [ite_true, show ¬ (2 = 3) from by omega, show ¬ (2 = 5) from by omega, show ¬ (2 = 6) from by omega,
    ite_false, List.nil_append, List.append_nil]
  rw [order_onF _ _ _ _ (by intro e he; simp only [ctlEffs, List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact ⟨rfl, by simp [LayerMap.rowKey]⟩)]
  rw [fold_onF (·.ctrl) (fun c v => { c with ctrl := v }) (fun _ _ => rfl) .control]
  simp only [cvOf, ctlEffs, ctl_order, ctl_fold, ctlOld, ctlBase]

open UNow in
/-- BRIDGE: with no rank-6 keyword rows, the keyword projection is the old fold over the layer-1 value -/
theorem kw6U_old (tb : Nat → TyV) (g : Game) (o : GO) (h : lsAll g 6 .ability = [])
    (hk : ∀ e ∈ desEff o ++ kwEffsOf g o, e.layer = .ability ∧ e.pos < LayerMap.rowKey) :
    kw6U tb g o = chars (l1 g o.p).kw (desEff o ++ kwEffsOf g o) := by
  have h6 : (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) = [] := uN_nil g 6 .ability _ _ h
  have v := view_marked tb g o 6 (·.kw) (fun c v => { c with kw := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).2.2.1 with h1 | h1
        · rw [h6] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, hcc])
    (by simp)
  unfold kw6U; rw [v, own_rank]
  simp only [ite_true, show ¬ (6 = 2) from by omega, show ¬ (6 = 3) from by omega, show ¬ (6 = 5) from by omega,
    ite_false, List.nil_append]
  rw [fold_two _ _ _ _ _ (by intro e he w; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he; rfl)]
  rw [order_onF _ _ _ _ hk, fold_onF (·.kw) (fun c v => { c with kw := v }) (fun _ _ => rfl) .ability]
  rfl

open UNow in
/-- BRIDGE: with no rank-12 rows, the keyword-parameter projection is the old fold -/
theorem kwP6U_eq (tb : Nat → TyV) (g : Game) (o : GO) (h : lsAllP g = [])
    (hk : ∀ e ∈ kwPEffsOf g o, e.layer = .ability ∧ e.pos < LayerMap.rowKey) :
    kwP6U tb g o = chars (kwpBase g o) (kwPEffsOf g o) := by
  have h12 := uP_nil g h
  have v := view_marked tb g o 6 (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).2.2.2 with h1 | h1
        · rw [h12] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, hcc])
    (by simp)
  unfold kwP6U; rw [v, own_rank]
  simp only [ite_true, show ¬ (6 = 2) from by omega, show ¬ (6 = 3) from by omega, show ¬ (6 = 5) from by omega,
    ite_false, List.nil_append]
  rw [fold_two' _ _ _ _ _ (by intro e he w; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he; rfl)]
  rw [order_onF _ _ _ _ hk, fold_onF (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl) .ability]
  rfl


open UNow in
theorem own_ctl (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) :
    (∀ c, ctlIn g (e.f c).ctrl = true) ∨ ∀ c, (e.f c).ctrl = c.ctrl := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, h0, rfl⟩ | ⟨w, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  · left; intro c
    unfold ctlEffs at h0; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h0
    simp only [List.mem_filter, Bool.and_eq_true] at hy
    exact hy.2.2
  all_goals exact Or.inr (fun c => rfl)

open UNow in
/-- every value the controller projection can take is the base controller, o's stored controller, a player in
the game (ctlIn), or 0: every record and row sets a player in the game or changes nothing -/
theorem ctlLiveU_cases (tb : Nat → TyV) (g : Game) (o : GO) (P : Nat → Prop) (hin : ∀ pl, ctlIn g pl = true → P pl)
    (ho : P o.p.ctrl) (hx : ∀ x ∈ g.objs, P x.p.ctrl) (h0 : P 0) : P (ctlLiveU tb g o) := by
  have base : ∀ x : GO, P x.p.ctrl → P (ctlBase g x) := by
    intro x hxc; unfold ctlBase; split
    · exact hin _ (by assumption)
    · exact hxc
  unfold ctlLiveU uNow uPass
  apply LayerMap.charPass_inv (fun m : LayerMap.M CV => ∀ j, P (m j).ctrl) _ _ _ _ ?_ ?_ o.p.id
  · intro j; unfold uBase; split
    · exact base o ho
    · split
      · rename_i x hf; exact base x (hx x (List.mem_of_find?_eq_some hf))
      · exact h0
  · intro e he m hm j
    rcases List.mem_append.1 (mem_uEs _ _ e he) with h1 | h1
    · rcases mem_uOwn g o e h1 with ⟨e0, h0', rfl⟩ | ⟨x, _, _, e0, h0', rfl⟩
      · show P (((LayerMap.lift o.p.id e0).f m) j).ctrl
        simp only [LayerMap.lift]; split
        · rcases own_ctl g o e0 h0' with k | k
          · exact hin _ (k _)
          · rw [k]; exact hm j
        · exact hm j
      · show P (((LayerMap.lift x.p.id e0).f m) j).ctrl
        simp only [LayerMap.lift]; split
        · rcases own_ctl g x e0 h0' with k | k
          · exact hin _ (k _)
          · rw [k]; exact hm j
        · exact hm j
    · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e h1
      show P (URow.g r m j).ctrl
      simp only [URow.g]; split
      · rcases (rows_keep g r (List.mem_of_getElem? hk) (m j)).1 with h2 | h2
        · rcases uC_ctl g r h2 (m j) with h3 | h3
          · rw [h3]; exact hm j
          · exact hin _ h3
        · rw [h2]; exact hm j
      · exact hm j

end CR.Gm
