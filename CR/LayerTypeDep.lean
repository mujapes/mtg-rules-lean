import CR.LayerType
/-!
# Layer 4 in the loop: 613.3 CDA-first, 613.8 dependency, 305.7, 604.2, 604.3 on `tyG` (the loop's WG.ty)

`tyG base g o` is the general pass `LayerPass.charPass` over the layer-4 rows of the store (tag 69, rank 4)
with the real CDA predicate `cdaT` and the real dependency `depT` (613.8a(b): applying one effect changes
the other's existence or what it applies to). All theorems are quantified over every game, object, rows.
-/
namespace CR.Gm
open CR.SB

theorem stepL_skip {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (es : List (CEff χ)) (c : χ) (r : Nat)
    (h : ∀ e ∈ es, e.layer.rank ≠ r) : LayerPass.stepL dep isCDA es c r = c := by
  unfold LayerPass.stepL
  rw [List.filter_eq_nil_iff.2 (fun e he => by simpa using h e he)]; rfl

/-- a store holding only layer-4 effects: the pass is layer 4 alone -/
theorem charPass_type {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (es : List (CEff χ)) (c : χ)
    (h : ∀ e ∈ es, e.layer = .type) : LayerPass.charPass dep isCDA c es =
      LayerPass.grp (LayerPass.depA dep isCDA) (LayerPass.grp (LayerPass.depA dep isCDA) c (es.filter isCDA)) (es.filter (! isCDA ·)) := by
  have sk : ∀ r c, r ≠ 4 → LayerPass.stepL dep isCDA es c r = c := fun r c hr =>
    stepL_skip dep isCDA es c r (fun e he => by rw [h e he]; simpa [Layer.rank] using Ne.symm hr)
  have h4 : es.filter (·.layer.rank == 4) = es := List.filter_eq_self.2 (fun e he => by rw [h e he]; rfl)
  unfold LayerPass.charPass
  show List.foldl _ c [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] = _
  simp only [List.foldl_cons, List.foldl_nil]
  rw [sk 10 _ (by decide), sk 9 _ (by decide), sk 8 _ (by decide), sk 7 _ (by decide), sk 6 _ (by decide),
    sk 5 _ (by decide), sk 3 _ (by decide), sk 2 _ (by decide), sk 1 _ (by decide)]
  unfold LayerPass.stepL; rw [h4]

theorem ce_type (rs : List TRow) : ∀ e ∈ rs.map TRow.ce, e.layer = .type := by
  intro e he; simp only [List.mem_map] at he; obtain ⟨r, _, rfl⟩ := he; rfl

theorem grp_nil {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (c : χ) : LayerPass.grp dep c [] = c := rfl

theorem grp_one {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (e : CEff χ) : LayerPass.grp dep c [e] = e.f c := rfl

open UNow in
/-- the type view of the one pass = its layer-4 stage alone (layers 2, 3, 5, 6 never touch types) -/
theorem tsV_stage (base) (g : Game) (o : GO) :
    tsV (uNow base g o) = tsV (LayerPass.charPass (depU (objIds g) (uRows g)) (cdaU (uRows g)) (uBase base g o)
      (order (uCes ((rowsT g).map uTr)))) := by
  unfold uNow uPass
  apply PassSim.charPass_sim tsV
  · rfl
  · intro r
    have all4 : ∀ e ∈ order (uCes ((rowsT g).map uTr)), e.layer.rank = 4 := by
      intro e he; obtain ⟨k, t, _, rfl⟩ := mem_order_ce g e he; rfl
    by_cases h4 : r = 4
    · subst h4; left
      rw [filt4, List.filter_eq_self.2 (fun e he => by simp [all4 e he])]
      refine ⟨rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro x y hxy e o he ho; exact dep4 g g rfl rfl x y hxy e o he ho
      · intro e he x y hxy; obtain ⟨k, t, _, rfl⟩ := mem_order_ce _ e he
        show tsV ((uTr t).g x) = tsV ((uTr t).g y); rw [tsV_uTr, tsV_uTr, hxy]
    · right; refine ⟨?_, ?_⟩
      · intro e he m
        have hr := (List.mem_filter.1 he).2
        rcases List.mem_append.1 (mem_uEs _ _ e (List.mem_filter.1 he).1) with h1 | h1
        · exact (uOwn_keeps g o e h1).2 m
        · obtain ⟨k, rr, hk, rfl⟩ := mem_uCes _ _ h1
          rcases uRows_get g k rr hk with ⟨t, _, rfl⟩ | hk2
          · simp [URow.ce, uTr, Layer.rank] at hr; exact absurd hr.symm h4
          · exact g_keeps rr hk2.2 m
      · intro e he; have := all4 e (List.mem_filter.1 he).1; have := (List.mem_filter.1 he).2; simp at this; omega

theorem order_pair {χ : Type} (x y : CEff χ) : order [x, y] = [x, y] ∨ order [x, y] = [y, x] := by
  unfold order; simp only [List.mergeSort_pair]; split
  · exact Or.inl rfl
  · exact Or.inr rfl

open UNow in
theorem tyG_view (base) (g : Game) (o : GO) : tyG base g o = (tsV (uNow base g o) o.p.id).ty := rfl

open UNow in
theorem uBase_view (base) (g : Game) (o : GO) : tsV (uBase base g o) = baseM base g o := tsV_uBase base g o

open UNow in
/-- the loop's layer 4 with exactly one store row -/
theorem tyG_one (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) :
    tyG base g o = (r.f (baseM base g o) o.p.id).ty := by
  rw [tyG_view, tsV_stage, hr]
  have hu : uCes ([r].map uTr) = [URow.ce 0 (uTr r)] := rfl
  rw [hu, show order [URow.ce 0 (uTr r)] = [URow.ce 0 (uTr r)] from by simp [order]]
  rw [charPass_type _ _ _ _ (by intro e he; simp at he; subst he; rfl)]
  have hx : ∀ (c : Bool), c = (cdaU (uRows g) (URow.ce 0 (uTr r))) → LayerPass.grp (LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g)))
      (LayerPass.grp (LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g))) (uBase base g o) ([URow.ce 0 (uTr r)].filter (cdaU (uRows g))))
      ([URow.ce 0 (uTr r)].filter (fun e => !cdaU (uRows g) e)) = (uTr r).g (uBase base g o) := by
    intro c hc; cases c
    · simp only [List.filter_cons, ← hc, List.filter_nil, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]; rfl
    · simp only [List.filter_cons, ← hc, List.filter_nil, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]; rfl
  rw [hx _ rfl, tsV_uTr, uBase_view]

theorem baseM_self (base) (g : Game) (o : GO) : baseM base g o o.p.id = ⟨UNow.baseTypeLine base g o, o.zone == .battlefield, false⟩ := by
  simp [baseM]

/-- 604.2: a (non-CDA) static ability's layer-4 effect does nothing while its source is off the battlefield -/
theorem static_off_bf (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hc : r.cda = false)
    (hz : (baseM base g o r.src).bf = false) : tyG base g o = UNow.baseTypeLine base g o := by
  rw [tyG_one base g o r hr]
  have : r.alive (baseM base g o) = false := by simp [TRow.alive, hc, hz]
  simp [TRow.f, this, baseM_self]

/-- 604.3 (and 702.73a, a CDA that "works everywhere"): an object's own characteristic-defining
layer-4 ability applies in EVERY zone (its rules text is not removed by an earlier effect) -/
theorem cda_every_zone (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hc : r.cda = true)
    (hs : r.src = o.p.id) (ht : r.tgt = (o.p.id : Int)) :
    tyG base g o = (r.ap ⟨UNow.baseTypeLine base g o, o.zone == .battlefield, false⟩).ty := by
  rw [tyG_one base g o r hr]
  have ha : r.alive (baseM base g o) = true := by simp [TRow.alive, hc, hs, baseM_self]
  have hh : r.hits (baseM base g o) o.p.id = true := by simp [TRow.hits, ht]
  simp [TRow.f, ha, hh, baseM_self]

/-- 702.73a changeling as a CDA row adding the creature subtypes S: the object has every one of them in every zone -/
theorem cda_adds_subs (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hc : r.cda = true)
    (hs : r.src = o.p.id) (ht : r.tgt = (o.p.id : Int)) (hm : r.md = 1) : ∀ x ∈ r.subs, x ∈ (tyG base g o).subs := by
  intro x hx; rw [cda_every_zone base g o r hr hc hs ht]
  simp [TRow.ap, hm, applyT, hx]

/-- 305.7: setting a land's subtype keeps its card types and creature status, replaces the old (listed)
land subtypes by the new ones, and removes the abilities of its rules text -/
theorem set_land_sub (r : TRow) (s : TS) (hm : r.md = 2) :
    (r.ap s).ty.ctype = s.ty.ctype ∧ (r.ap s).ty.cre = s.ty.cre ∧
    (r.ap s).ty.subs = s.ty.subs.filter (fun x => !r.drop.contains x) ++ r.subs ∧ (r.ap s).lost = true := by
  simp [TRow.ap, hm]

/-- 305.7 with 604.2: once a land's subtype is set, every layer-4 effect of its own static abilities stops existing -/
theorem set_land_kills (r q : TRow) (m : TM) (hm : r.md = 2) (ha : r.alive m = true) (hh : r.hits m q.src = true) :
    q.alive (r.f m) = false := by
  have e : r.f m q.src = r.ap (m q.src) := by simp [TRow.f, ha, hh]
  simp [TRow.alive, e, (set_land_sub r (m q.src) hm).2.2.2]

/-- 305.7 in the loop -/
theorem set_land_loop (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hm : r.md = 2)
    (ha : r.alive (baseM base g o) = true) (hh : r.hits (baseM base g o) o.p.id = true) :
    (tyG base g o).ctype = (UNow.baseTypeLine base g o).ctype ∧ (tyG base g o).cre = (UNow.baseTypeLine base g o).cre ∧
    (tyG base g o).subs = (UNow.baseTypeLine base g o).subs.filter (fun x => !r.drop.contains x) ++ r.subs := by
  rw [tyG_one base g o r hr]
  simp only [TRow.f, ha, hh, Bool.and_self, if_true, baseM_self]
  have := set_land_sub r ⟨UNow.baseTypeLine base g o, o.zone == .battlefield, false⟩ hm
  exact ⟨this.1, this.2.1, this.2.2.1⟩

open UNow in
theorem cdaU_pair (g : Game) (n c : TRow) (hr : rowsT g = [n, c]) :
    cdaU (uRows g) (URow.ce 0 (uTr n)) = n.cda ∧ cdaU (uRows g) (URow.ce 1 (uTr c)) = c.cda := by
  have h0 := uRows_prefix g 0 n (by rw [hr]; rfl)
  have h1 := uRows_prefix g 1 c (by rw [hr]; rfl)
  simp only [cdaU, uRowOf_ce _ _ _ h0, uRowOf_ce _ _ _ h1]; exact ⟨rfl, rfl⟩

open UNow in
/-- 613.3 IN THE LOOP: a characteristic-defining layer-4 effect is applied before an other layer-4
effect, whatever their timestamps -/
theorem cda_first_loop (base) (g : Game) (o : GO) (n c : TRow) (hr : rowsT g = [n, c]) (hn : n.cda = false)
    (hc : c.cda = true) (_hts : n.ts ≠ c.ts) :
    tyG base g o = (n.f (c.f (baseM base g o)) o.p.id).ty := by
  rw [tyG_view, tsV_stage]
  obtain ⟨c0, c1⟩ := cdaU_pair g n c hr
  rw [hr]
  have hu : uCes ([n, c].map uTr) = [URow.ce 0 (uTr n), URow.ce 1 (uTr c)] := rfl
  rw [hu]
  have ty4 : ∀ e ∈ order [URow.ce 0 (uTr n), URow.ce 1 (uTr c)], e.layer = .type := by
    intro e he; have := (order_perm _).mem_iff.1 he; simp at this; rcases this with rfl | rfl <;> rfl
  rw [charPass_type _ _ _ _ ty4]
  have key : ∀ l, (l = [URow.ce 0 (uTr n), URow.ce 1 (uTr c)] ∨ l = [URow.ce 1 (uTr c), URow.ce 0 (uTr n)]) →
      l.filter (cdaU (uRows g)) = [URow.ce 1 (uTr c)] ∧ l.filter (fun e => !cdaU (uRows g) e) = [URow.ce 0 (uTr n)] := by
    intro l hl; rcases hl with rfl | rfl <;> simp [c0, c1, hn, hc]
  obtain ⟨k1, k2⟩ := key _ (order_pair _ _)
  rw [k1, k2, grp_one, grp_one]
  show (tsV ((uTr n).g ((uTr c).g (uBase base g o))) o.p.id).ty = _
  rw [tsV_uTr, tsV_uTr, uBase_view]

open UNow in
/-- 613.8 IN THE LOOP: two non-CDA layer-4 effects where applying a removes the existence of b (e.g. a
type-setting effect that takes away the ability of b's source) and b changes neither a's existence nor
what a applies to: a is applied first and b never applies, WHATEVER THE TIMESTAMPS (also when b is older) -/
theorem dep_order_loop (base) (g : Game) (o : GO) (a b : TRow) (hr : rowsT g = [b, a])
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts ≠ b.ts)
    (hk1 : b.alive (baseM base g o) = true) (hk2 : b.alive (a.f (baseM base g o)) = false)
    (hi1 : a.alive (b.f (baseM base g o)) = a.alive (baseM base g o))
    (hi2 : ∀ i ∈ g.objs.map (·.p.id), a.hits (b.f (baseM base g o)) i = a.hits (baseM base g o) i) :
    tyG base g o = (a.f (baseM base g o) o.p.id).ty := by
  rw [tyG_view, tsV_stage]
  obtain ⟨c0, c1⟩ := cdaU_pair g b a hr
  have r0 := uRowOf_ce _ _ _ (uRows_prefix g 0 b (by rw [hr]; rfl))
  have r1 := uRowOf_ce _ _ _ (uRows_prefix g 1 a (by rw [hr]; rfl))
  rw [hr]
  have hu : uCes ([b, a].map uTr) = [URow.ce 0 (uTr b), URow.ce 1 (uTr a)] := rfl
  rw [hu]
  have ty4 : ∀ e ∈ order [URow.ce 0 (uTr b), URow.ce 1 (uTr a)], e.layer = .type := by
    intro e he; have := (order_perm _).mem_iff.1 he; simp at this; rcases this with rfl | rfl <;> rfl
  rw [charPass_type _ _ _ _ ty4]
  generalize hm : uBase base g o = m
  have hv : tsV m = baseM base g o := by rw [← hm]; exact uBase_view base g o
  rw [← hv] at hk1 hk2 hi1 hi2
  generalize hB : URow.ce 0 (uTr b) = B at *
  generalize hA : URow.ce 1 (uTr a) = A at *
  have fA : ∀ x, tsV (A.f x) = a.f (tsV x) := by intro x; rw [← hA]; exact tsV_uTr a x
  have fB : ∀ x, tsV (B.f x) = b.f (tsV x) := by intro x; rw [← hB]; exact tsV_uTr b x
  have key : ∀ l, (l = [B, A] ∨ l = [A, B]) → l.filter (cdaU (uRows g)) = [] ∧ l.filter (fun e => !cdaU (uRows g) e) = l := by
    intro l hl; rcases hl with rfl | rfl <;> simp [c0, c1, ha, hb]
  obtain ⟨k1, k2⟩ := key _ (order_pair _ _)
  rw [k1, k2, grp_nil]
  generalize hD : LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g)) = D
  have dab : D m A B = false := by
    subst hD
    have hany : ((objIds g).any fun i => (uTr a).hits m i != (uTr a).hits (B.f m) i) = false := by
      simp only [List.any_eq_false]; intro i hi; simp [uTr_hits, fB, hi2 i hi]
    simp only [LayerPass.depA, depU, r1]; rw [uTr_alive, uTr_alive, fB, hi1, hany]; simp
  have dba : D m B A = true := by
    subst hD
    simp only [LayerPass.depA, depU, r0, c0, c1, ha, hb]; rw [uTr_alive, uTr_alive, fA, hk1, hk2]
    rw [← hA, ← hB]; simp [URow.ce, uTr]
  have tsA : A.ts = a.ts := by rw [← hA]; rfl
  have tsB : B.ts = b.ts := by rw [← hB]; rfl
  have kb : tsV (B.f (A.f m)) = tsV (A.f m) := by
    rw [fB, fA]; funext i; simp [TRow.f, hk2]
  have pick : ∀ l, (l = [B, A] ∨ l = [A, B]) → tsV (LayerPass.grp D m l) = a.f (tsV m) := by
    intro l hl
    have ra : ready D m l A = true := by
      rcases hl with rfl | rfl <;> simp only [ready, List.any_cons, List.any_nil, dab, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false]
    have rb : ready D m l B = false := by
      have hne : (A.ts != B.ts) = true := by simp [tsA, tsB, hts]
      rcases hl with rfl | rfl <;> simp only [ready, List.any_cons, List.any_nil, dba, hne, bne_self_eq_false, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true, Bool.true_or]
    rcases hl with rfl | rfl
    · have bt : better D m [B, A] B A = false := by simp [better, depRank, ra, rb]; split <;> simp
      show tsV (sched D 2 m [B, A]).1 = _
      simp only [sched, takeBest, bt, Bool.false_eq_true, ite_false]
      show tsV (B.f (A.f m)) = _; rw [kb, fA]
    · have bt : better D m [A, B] A B = true := by simp [better, depRank, ra, rb]; split <;> simp
      show tsV (sched D 2 m [A, B]).1 = _
      simp only [sched, takeBest, bt, ite_true]
      show tsV (B.f (A.f m)) = _; rw [kb, fA]
  rw [pick _ (order_pair _ _), hv]
