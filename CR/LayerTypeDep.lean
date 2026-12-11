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

/-- the loop's layer 4 with exactly one store row -/
theorem tyG_one (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) :
    tyG base g o = (r.f (baseM base g o) o.p.id).ty := by
  rw [tyG_eq]; unfold passT; rw [charPass_type _ _ _ _ (ce_type _), hr]
  cases hc : r.cda
  · have h1 : ([r].map TRow.ce).filter (cdaT [r]) = [] := by simp [cdaT, TRow.ce, hc]
    have h2 : ([r].map TRow.ce).filter (fun e => !cdaT [r] e) = [r.ce] := by simp [cdaT, TRow.ce, hc]
    rw [h1, h2]; rfl
  · have h1 : ([r].map TRow.ce).filter (cdaT [r]) = [r.ce] := by simp [cdaT, TRow.ce, hc]
    have h2 : ([r].map TRow.ce).filter (fun e => !cdaT [r] e) = [] := by simp [cdaT, TRow.ce, hc]
    rw [h1, h2]; rfl

theorem baseM_self (base) (g : Game) (o : GO) : baseM base g o o.p.id = ⟨tyOld base g (keyT g o), o.zone == .battlefield, false⟩ := by
  simp [baseM]

/-- 604.2: a (non-CDA) static ability's layer-4 effect does nothing while its source is off the battlefield -/
theorem static_off_bf (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hc : r.cda = false)
    (hz : (baseM base g o r.src).bf = false) : tyG base g o = tyOld base g (keyT g o) := by
  rw [tyG_one base g o r hr]
  have : r.alive (baseM base g o) = false := by simp [TRow.alive, hc, hz]
  simp [TRow.f, this, baseM_self]

/-- 604.3 (and 702.73a, a CDA that "works everywhere"): an object's own characteristic-defining
layer-4 ability applies in EVERY zone (its rules text is not removed by an earlier effect) -/
theorem cda_every_zone (base) (g : Game) (o : GO) (r : TRow) (hr : rowsT g = [r]) (hc : r.cda = true)
    (hs : r.src = o.p.id) (ht : r.tgt = (o.p.id : Int)) :
    tyG base g o = (r.ap ⟨tyOld base g (keyT g o), o.zone == .battlefield, false⟩).ty := by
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
    (tyG base g o).ctype = (tyOld base g (keyT g o)).ctype ∧ (tyG base g o).cre = (tyOld base g (keyT g o)).cre ∧
    (tyG base g o).subs = (tyOld base g (keyT g o)).subs.filter (fun x => !r.drop.contains x) ++ r.subs := by
  rw [tyG_one base g o r hr]
  simp only [TRow.f, ha, hh, Bool.and_self, if_true, baseM_self]
  have := set_land_sub r ⟨tyOld base g (keyT g o), o.zone == .battlefield, false⟩ hm
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- 613.3 IN THE LOOP: a characteristic-defining layer-4 effect is applied before an other layer-4
effect, whatever their timestamps -/
theorem cda_first_loop (base) (g : Game) (o : GO) (n c : TRow) (hr : rowsT g = [n, c]) (hn : n.cda = false)
    (hc : c.cda = true) (hts : n.ts ≠ c.ts) :
    tyG base g o = (n.f (c.f (baseM base g o)) o.p.id).ty := by
  rw [tyG_eq]; unfold passT; rw [charPass_type _ _ _ _ (ce_type _), hr]
  have h1 : ([n, c].map TRow.ce).filter (cdaT [n, c]) = [c.ce] := by
    simp [cdaT, TRow.ce, hc, hn, hts, Ne.symm hts]
  have h2 : ([n, c].map TRow.ce).filter (fun e => !cdaT [n, c] e) = [n.ce] := by
    simp [cdaT, TRow.ce, hc, hn, hts, Ne.symm hts]
  rw [h1, h2]; rfl

/-- 613.8 IN THE LOOP: two non-CDA layer-4 effects where applying a removes the existence of b (e.g. a
type-setting effect that takes away the ability of b's source) and b changes neither a's existence nor
what a applies to: a is applied first and b never applies, WHATEVER THE TIMESTAMPS (also when b is older) -/
theorem dep_order_loop (base) (g : Game) (o : GO) (a b : TRow) (hr : rowsT g = [b, a])
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts ≠ b.ts)
    (hk1 : b.alive (baseM base g o) = true) (hk2 : b.alive (a.f (baseM base g o)) = false)
    (hi1 : a.alive (b.f (baseM base g o)) = a.alive (baseM base g o))
    (hi2 : ∀ i ∈ g.objs.map (·.p.id), a.hits (b.f (baseM base g o)) i = a.hits (baseM base g o) i) :
    tyG base g o = (a.f (baseM base g o) o.p.id).ty := by
  rw [tyG_eq]; unfold passT; rw [charPass_type _ _ _ _ (ce_type _), hr]
  generalize hm : baseM base g o = m at *
  have h1 : ([b, a].map TRow.ce).filter (cdaT [b, a]) = [] := by simp [cdaT, TRow.ce, ha, hb]
  have h2 : ([b, a].map TRow.ce).filter (fun e => !cdaT [b, a] e) = [b.ce, a.ce] := by simp [cdaT, TRow.ce, ha, hb]
  rw [h1, h2, grp_nil]
  generalize hD : LayerPass.depA (depT (g.objs.map (·.p.id)) [b, a]) (cdaT [b, a]) = D
  have dab : D m a.ce b.ce = false := by
    subst hD
    have hba : (b.ts == a.ts) = false := by simp [Ne.symm hts]
    have hf : [b, a].find? (·.ts == a.ts) = some a := by simp [List.find?, hba]
    have hany : ((g.objs.map (·.p.id)).any fun i => a.hits m i != a.hits (b.f m) i) = false := by
      simp only [List.any_eq_false]; intro i hi; simp [hi2 i hi]
    simp [LayerPass.depA, depT, TRow.ce, hf, hi1, hany]
  have dba : D m b.ce a.ce = true := by
    subst hD
    have hf : [b, a].find? (·.ts == b.ts) = some b := by simp [List.find?]
    simp [LayerPass.depA, depT, TRow.ce, hf, hk1, hk2, cdaT, ha, hb]
  have ra : ready D m [b.ce, a.ce] a.ce = true := by
    simp only [ready, List.any_cons, List.any_nil, dab, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false]
  have rb : ready D m [b.ce, a.ce] b.ce = false := by
    have hne : (a.ce.ts != b.ce.ts) = true := by simp [TRow.ce, hts]
    simp only [ready, List.any_cons, List.any_nil, dba, hne, bne_self_eq_false, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true]
  have bt : better D m [b.ce, a.ce] b.ce a.ce = false := by
    simp [better, depRank, ra, rb]; split <;> simp
  have kb : b.f (a.f m) = a.f m := by funext i; simp [TRow.f, hk2]
  have key : LayerPass.grp D m [b.ce, a.ce] = a.f m := by
    show (sched D 2 m [b.ce, a.ce]).1 = a.f m
    simp only [sched, takeBest, bt, Bool.false_eq_true, ite_false]
    exact kb
  rw [key]
