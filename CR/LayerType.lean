import CR.GameWin
import CR.SubtypeType
import CR.GameStatic
import CR.PassSim
/-!
# 613.1d layer 4 (type-changing) as a window rule, step 1 (see PLAN-cardtypes.md)
`ty g o` gives an object's card-type bits, creature bit and subtypes after type-changing effects.
`setTY` writes them, then 205.3d drops subtypes whose type is gone (SubtypeType.clean).
Not yet in WG: this file proves the facts the window proofs will need.
-/
namespace CR.Gm
open CR.SB

theorem μ_lay (typeOf ty pt) (g : Game) : μ (lay typeOf ty pt g) = μ g := by
  unfold lay; rw [μ_setPT, μ_setTY]

/-- THEOREM (117.5 + 613 layers 4 and 7 + 205.3d): the window with types recomputed before
power/toughness every round ends with no SBA applying to the recomputed board, no trigger
waiting, and every object's subtypes matching its types once recomputed -/
theorem window_ready_typed (typeOf ty pt) (abil : GO → List GPat) (n active : Nat) (s : WG) :
    applies (lay typeOf ty pt (window (wsysR (lay typeOf ty pt) (μ_lay typeOf ty pt) abil) n active s).g) = false ∧
    (window (wsysR (lay typeOf ty pt) (μ_lay typeOf ty pt) abil) n active s).pend = [] :=
  ⟨(window_ready (wsysR (lay typeOf ty pt) (μ_lay typeOf ty pt) abil) n active s).1,
   chosen_eq_nil _ _ (window_ready (wsysR (lay typeOf ty pt) (μ_lay typeOf ty pt) abil) n active s).2⟩

theorem lay_subsOK (typeOf ty pt) (g : Game) (o : GO) (h : o ∈ (lay typeOf ty pt g).objs) :
    SubtypeType.subsOK typeOf o.p = true := by
  obtain ⟨x, hx, rfl⟩ := mem_setPT pt _ o h
  have := setTY_subsOK typeOf ty g x hx
  have e := hasType_congr (upd pt (setTY typeOf ty g) x).p x.p (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
  simp only [SubtypeType.subsOK, SubtypeType.fits_congr _ _ e] at this ⊢; simpa [upd] using this

/-- Every known subtype on the layered object is returned by the
reader for its own card type, even when the object has other card types. -/
theorem lay_subtype_correlated (typeOf ty pt) (g : Game) (o : GO) (subtype cardType : Nat)
    (object : o ∈ (lay typeOf ty pt g).objs) (present : subtype ∈ o.p.subs)
    (correlation : typeOf subtype = some cardType) :
    subtype ∈ SubtypeType.subtypesFor typeOf o.p cardType := by
  have typed := lay_subsOK typeOf ty pt g o object
  unfold SubtypeType.subsOK at typed
  have fits := List.all_eq_true.mp typed subtype present
  rw [correlation] at fits
  exact (SubtypeType.subtypesFor_mem typeOf o.p cardType subtype).mpr ⟨fits, present, correlation⟩

/-- with no type-changing effects (and subtypes already legal) layer 4 is the identity -/
theorem setTY_none (typeOf) (g : Game) (h : ∀ o ∈ g.objs, SubtypeType.subsOK typeOf o.p = true) :
    setTY typeOf tyNone g = g := by
  cases g with | mk objs =>
  simp only [setTY]; congr 1
  exact (List.map_congr_left (fun o ho => updT_none typeOf _ o (h o ho))).trans (List.map_id objs)

/-- THEOREM (refinement): with no type-changing effects the typed layer step is exactly today's
P/T-only step, so the typed window generalises the current one -/
theorem lay_none (typeOf pt) (g : Game) (h : ∀ o ∈ g.objs, SubtypeType.subsOK typeOf o.p = true) :
    lay typeOf tyNone pt g = setPT pt g := by
  unfold lay; rw [setTY_none typeOf g h]

/-! ## a concrete layer-4 rule: printed types + type-changing effects in timestamp order -/

/-- THEOREM: the effect-driven rule is stable for any P/T rule, so it can be the game's layer 4 -/
theorem tyD_stable (typeOf) (base ds) (pt : Game → GO → Nat × Int) : TyStable typeOf (tyD base ds) pt := by
  intro g o; rfl

/-- THEOREM (702.122a with layer 4): a crewed Vehicle stays a creature through recomputation,
unless a later effect sets its types -/
theorem crewed_creature (base) (g : Game) (o : GO) (h : o.p.kw.testBit Flag.eotCre = true) :
    (tyD base [] g o).cre = true := by
  simp [tyD, start, h]

/-- 205.1a: a later "becomes a [type]" (set) wins over everything before it, except that an instant
or sorcery keeps that card type (R20) -/
theorem set_wins (base) (ds : List TEff) (e : TEff) (g : Game) (o : GO) (he : e.id = o.p.id) (hs : e.set = true) :
    tyD base (ds ++ [e]) g o = { e.v with ctype := e.v.ctype ||| ((tyD base ds g o).ctype &&& isMask) } := by
  simp [tyD, List.foldl_append, he, applyT, hs]

/-- a WG whose layer 4 is driven by type-changing effects -/
def wgT (typeOf : Nat → Option Nat) (base : Nat → TyV) (ds : List TEff) (s : WG) : WG :=
  { s with tyOf := typeOf, ty := tyD base ds, tyS := tyD_stable typeOf base ds s.pt }

/-! ## type-changing effects created during the game (stored in Game.teffs) -/


theorem tyOld_default (base) (g : Game) (o : GO) (h : g.teffAP = []) (hx : g.ext 20 = []) : tyOld base g o = tyD base (g.teffs.map teOf) g o := by
  simp [tyOld, apTE, h, hx]


/-- 613.8a(b) on the store: e depends on o when applying o changes e's existence or what it applies to
(over the game's objects) -/
def depT (ids : List Nat) (rs : List TRow) (m : TM) (e o : CEff TM) : Bool :=
  match rs.find? (·.ts == e.ts) with
  | some r => r.alive m != r.alive (o.f m) || ids.any (fun i => r.hits m i != r.hits (o.f m) i)
  | none => false

/-- 613.3: the effect comes from a characteristic-defining ability -/
def cdaT (rs : List TRow) (e : CEff TM) : Bool := rs.any (fun r => r.ts == e.ts && r.cda)


/-- the pass starts from every object's pre-store layer-4 value (o itself for its own id), from layer 1 -/
def baseM (base : Nat → TyV) (g : Game) (o : GO) : TM := fun i =>
  if i == o.p.id then ⟨UNow.baseTypeLine base g o, o.zone == .battlefield, false⟩ else
  match g.objs.find? (·.p.id == i) with
  | some x => ⟨UNow.baseTypeLine base g x, x.zone == .battlefield, false⟩
  | none => ⟨⟨0, false, []⟩, false, false⟩

/-- the general pass (LayerPass.charPass) with real CDA-first and real dependency over the store -/
def passT (base : Nat → TyV) (g : Game) (o : GO) : TM :=
  LayerPass.charPass (depT (g.objs.map (·.p.id)) (rowsT g)) (cdaT (rowsT g)) (baseM base g o) ((rowsT g).map TRow.ce)


theorem stepL_nil {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (c : χ) (r : Nat) : LayerPass.stepL dep isCDA [] c r = c := by
  simp [LayerPass.stepL, LayerPass.grp, sched]

theorem charPass_nil {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (c : χ) : LayerPass.charPass dep isCDA c [] = c := by
  unfold LayerPass.charPass; rw [show LayerPass.stepL dep isCDA ([] : List (CEff χ)) = fun c _ => c from funext fun c => funext fun r => stepL_nil dep isCDA c r]
  generalize List.range' 1 10 = l; induction l generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih c

theorem tyOld_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) :
    tyOld base (lay typeOf ty pt g) (layo typeOf ty pt g x) = tyOld base g x := rfl

theorem layo_id (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) : (layo typeOf ty pt g x).p.id = x.p.id :=
  (updT_keeps typeOf ty g x).2.1

theorem layo_zone (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) : (layo typeOf ty pt g x).zone = x.zone :=
  (updT_keeps typeOf ty g x).1

theorem lay_objs (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) : (lay typeOf ty pt g).objs = g.objs.map (layo typeOf ty pt g) := by
  simp [lay, setPT, setTY, layo, List.map_map]

theorem erG_lay (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) : erG (lay typeOf ty pt g) = erG g := by
  simp only [erG, lay, setPT, setTY, List.map_map]
  all_goals first | rfl | (congr 1; apply List.map_congr_left; intro o _; simp [upd, updT, SubtypeType.clean, erP, Function.comp_def])

/-- layer 1 (copiable values) does not read what layers 4 and 7 write -/
theorem l1k_lay (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) :
    l1k (lay typeOf ty pt g) (layo typeOf ty pt g x) = l1k g x := by
  unfold l1k; rw [erG_lay]; congr 1
  all_goals simp [erP, layo, upd, updT, SubtypeType.clean]

theorem tyOld_keyT_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) :
    tyOld base (lay typeOf ty pt g) (keyT (lay typeOf ty pt g) (layo typeOf ty pt g x)) = tyOld base g (keyT g x) := by
  unfold keyT; rw [l1k_lay]; rfl

theorem baseTypeLine_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) :
    UNow.baseTypeLine base (lay typeOf ty pt g) (layo typeOf ty pt g o) =
      UNow.baseTypeLine base g o := by
  unfold UNow.baseTypeLine
  have hidden : blankCommandCard (lay typeOf ty pt g) (layo typeOf ty pt g o) = blankCommandCard g o := by
    unfold blankCommandCard
    rw [layo_id, layo_zone]
    rfl
  rw [hidden, tyOld_keyT_lay]

theorem baseM_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) :
    baseM base (lay typeOf ty pt g) (layo typeOf ty pt g o) = baseM base g o := by
  funext i; unfold baseM
  rw [layo_id, baseTypeLine_lay, layo_zone, lay_objs, List.find?_map]
  have hp : ((fun y : GO => y.p.id == i) ∘ layo typeOf ty pt g) = (fun y : GO => y.p.id == i) := by
    funext y; simp [layo_id]
  rw [hp]; split
  · rfl
  · cases g.objs.find? (fun y => y.p.id == i) with
    | none => rfl
    | some x => simp only [Option.map_some]; rw [baseTypeLine_lay, layo_zone]

end CR.Gm

namespace CR.UNow
open CR CR.Gm CR.SB CR.LayerMap

theorem tsV_uBase (tb : Nat → TyV) (g : Game) (o : GO) : tsV (uBase tb g o) = baseM tb g o := by
  funext j; simp only [tsV, uBase, baseM]; split
  · rfl
  · cases g.objs.find? (·.p.id == j) <;> rfl

/-- THEOREM (layer 4 alone decides the type view): with no layer-4 row in the store, the one pass leaves every
object's types, battlefield bit and 305.7 flag at the start value (layers 2, 3, 5, 6 never touch them) -/
theorem tsV_uNow_old (tb : Nat → TyV) (g : Game) (o : GO) (h : rowsT g = []) : tsV (uNow tb g o) = baseM tb g o := by
  rw [← tsV_uBase]; unfold uNow uPass
  apply PassSim.charPass_pres tsV
  intro e he
  rcases List.mem_append.1 (mem_uEs _ _ e he) with h1 | h1
  · exact (uOwn_keeps g o e h1).2
  · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e h1
    rcases uRows_get g k r hk with ⟨t, ht, _⟩ | hr
    · rw [h] at ht; cases ht
    · exact g_keeps r hr.2

/-- BRIDGE: with no layer-4 rows the type projection of the one pass is the pre-store layer-4 fold -/
theorem tyU_old (tb : Nat → TyV) (g : Game) (o : GO) (h : rowsT g = []) : tyU tb g o = baseTypeLine tb g o := by
  have := congrFun (tsV_uNow_old tb g o h) o.p.id
  simp only [tsV, CV.tv, baseM] at this; unfold tyU; simp at this; rw [this.1]


/-! ## Layer 4 of the one pass is stable under the window's recomputation (WG.tyS) -/

theorem own_no4 (g : Game) (o : GO) : (uOwn g o).filter (·.layer.rank == 4) = [] :=
  List.filter_eq_nil_iff.2 (fun e he => by simpa using (uOwn_keeps g o e he).1)

/-- the layer-4 stage of the one pass: exactly the store's type rows, in 613.7 order -/
theorem filt4 (g : Game) (o : GO) :
    (uEs (uOwn g o) (uRows g)).filter (·.layer.rank == 4) = order (uCes ((rowsT g).map uTr)) := by
  rw [filter_flatMap_range _ _ 4 (by simp)]
  congr 1
  rw [List.filter_append, own_no4, List.nil_append]
  unfold uCes uRows; rw [List.zipIdx_append, List.map_append, List.filter_append]
  have h2 : (((rowsT g).map uTr).zipIdx.map fun p => URow.ce p.2 p.1).filter (·.layer.rank == 4) =
      ((rowsT g).map uTr).zipIdx.map fun p => URow.ce p.2 p.1 := by
    apply List.filter_eq_self.2; intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨t, _, ht⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hp)
    simp [URow.ce, ← ht, uTr, Layer.rank]
  rw [h2]
  have h3 : ∀ (B : List URow) (n : Nat), (∀ r ∈ B, KeepsTv r) →
      ((B.zipIdx n).map fun p => URow.ce p.2 p.1).filter (·.layer.rank == 4) = [] := by
    intro B n hB; apply List.filter_eq_nil_iff.2; intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have := (hB _ (List.fst_mem_of_mem_zipIdx hp)).1
    simp [URow.ce, this]
  rw [h3 _ _ (fun r hr => rest_keeps g r hr), List.append_nil]

theorem uRows_prefix (g : Game) (k : Nat) (t : TRow) (h : ((rowsT g).map uTr)[k]? = some (uTr t)) :
    (uRows g)[k]? = some (uTr t) := by
  unfold uRows; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem mem_order_ce (g : Game) (e : CEff (M CV)) (h : e ∈ order (uCes ((rowsT g).map uTr))) :
    ∃ k t, ((rowsT g).map uTr)[k]? = some (uTr t) ∧ e = URow.ce k (uTr t) := by
  obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e ((order_perm _).mem_iff.1 h)
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
  exact ⟨k, t, hk, rfl⟩

theorem uTr_alive (t : TRow) (m : M CV) : (uTr t).alive m = t.alive (tsV m) := rfl

theorem uTr_hits (t : TRow) (m : M CV) (i : Nat) : (uTr t).hits m i = t.hits (tsV m) i := by
  simp only [URow.hits, TRow.hits, uTr, tsV, CV.tv]; rfl

/-- the layer-4 stage reads only the type view: its CDA flags and 613.8 dependency verdicts agree for every two
maps with the same type view, in any two games whose store has the same type rows -/
theorem dep4 (g g' : Game) (hT : rowsT g' = rowsT g) (hi : objIds g' = objIds g) (x y : M CV) (hxy : tsV x = tsV y)
    (e o : CEff (M CV)) (he : e ∈ order (uCes ((rowsT g).map uTr))) (ho : o ∈ order (uCes ((rowsT g).map uTr))) :
    LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g)) x e o =
      LayerPass.depA (depU (objIds g') (uRows g')) (cdaU (uRows g')) y e o := by
  obtain ⟨k, t, hk, rfl⟩ := mem_order_ce g e he
  obtain ⟨k', t', hk', rfl⟩ := mem_order_ce g _ ho
  have r1 := uRowOf_ce _ k _ (uRows_prefix g k t hk)
  have r2 := uRowOf_ce _ k _ (uRows_prefix g' k t (by rw [hT]; exact hk))
  have r1' := uRowOf_ce _ k' _ (uRows_prefix g k' t' hk')
  have r2' := uRowOf_ce _ k' _ (uRows_prefix g' k' t' (by rw [hT]; exact hk'))
  have of : ∀ m, tsV ((URow.ce k' (uTr t')).f m) = t'.f (tsV m) := fun m => tsV_uTr t' m
  simp only [LayerPass.depA, cdaU, depU, r1, r2, r1', r2', hi, uTr_alive, uTr_hits, of, hxy]

theorem objIds_lay (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) : objIds (lay typeOf ty pt g) = objIds g := by
  simp [objIds, lay_objs, List.map_map, Function.comp_def, layo_id]

theorem stationTypeRows_lay (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) :
    stationTypeRows (lay typeOf ty pt g) = stationTypeRows g := by
  have forms : stationForms (lay typeOf ty pt g) = stationForms g := rfl
  unfold stationTypeRows
  rw [forms]
  cases registered : stationForms g with
  | nil => rfl
  | cons form rest =>
    change (lay typeOf ty pt g).objs.filterMap (stationTypeRow (form :: rest) (lay typeOf ty pt g)) =
      g.objs.filterMap (stationTypeRow (form :: rest) g)
    rw [lay_objs, List.filterMap_map]
    congr 1
    funext o
    simp only [Function.comp_def, stationTypeRow, stationFormFor, layo_zone, layo_id,
      l1k_lay, onBf] <;> rfl

/-- THEOREM (WG.tyS for the one pass): recomputing layers 4 + 7 into the records (the window step `lay`, with
ANY type and P/T rule) never changes the type view of the one pass -/
theorem tsV_lay (typeOf ty) (pt : Game → GO → Nat × Int) (tb : Nat → TyV) (g : Game) (o : GO) :
    tsV (uNow tb (lay typeOf ty pt g) (layo typeOf ty pt g o)) = tsV (uNow tb g o) := by
  have hT : rowsT (lay typeOf ty pt g) = rowsT g := by
    unfold rowsT; rw [stationTypeRows_lay]; rfl
  unfold uNow uPass
  apply PassSim.charPass_sim tsV
  · rw [tsV_uBase, tsV_uBase, baseM_lay]
  · intro r
    by_cases h4 : r = 4
    · subst h4; left
      rw [filt4, filt4, hT]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro e he; obtain ⟨k, t, hk, rfl⟩ := mem_order_ce g e he
        simp only [cdaU, uRowOf_ce _ k _ (uRows_prefix g k t hk),
          uRowOf_ce _ k _ (uRows_prefix (lay typeOf ty pt g) k t (by rw [hT]; exact hk))]
      · intro x y hxy e o he ho; exact dep4 (lay typeOf ty pt g) g hT.symm (objIds_lay typeOf ty pt g).symm x y hxy e o (by rwa [hT]) (by rwa [hT])
      · intro e he x y hxy; obtain ⟨k, t, _, rfl⟩ := mem_order_ce _ e (by rw [hT]; exact he)
        show tsV ((uTr t).g x) = tsV ((uTr t).g y); rw [tsV_uTr, tsV_uTr, hxy]
    · right
      have keep : ∀ (g : Game) (o : GO) e, e ∈ (uEs (uOwn g o) (uRows g)).filter (·.layer.rank == r) →
          ∀ m, tsV (e.f m) = tsV m := by
        intro g o e he
        have hr := (List.mem_filter.1 he).2
        rcases List.mem_append.1 (mem_uEs _ _ e (List.mem_filter.1 he).1) with h1 | h1
        · exact (uOwn_keeps g o e h1).2
        · obtain ⟨k, rr, hk, rfl⟩ := mem_uCes _ _ h1
          rcases uRows_get g k rr hk with ⟨t, _, rfl⟩ | hk2
          · simp [URow.ce, uTr, Layer.rank] at hr; exact absurd hr.symm h4
          · exact g_keeps rr hk2.2
      exact ⟨keep _ _, keep _ _⟩

/-- THEOREM: the type projection of the one pass is a valid WG.ty (stable under the window step) -/
theorem tyU_stable (typeOf) (tb : Nat → TyV) (pt : Game → GO → Nat × Int) : TyStable typeOf (tyU tb) pt := by
  intro g o
  have := congrFun (tsV_lay typeOf (tyU tb) pt tb g o) o.p.id
  unfold tyU; rw [layo_id]; exact congrArg TS.ty this

end CR.UNow

namespace CR.Gm
open CR.SB

/-- 613.1d layer 4 as the loop reads it (WG.ty = tyG base): THE TYPE PROJECTION OF THE ONE LAYER PASS
(`UNow.uNow`: every layer, every store rank, selectors read on the live map) -/
def tyG (base : Nat → TyV) : Game → GO → TyV := fun g o => (UNow.uNow base g o o.p.id).ty

/-- BRIDGE: tyG is the projection of the one pass -/
theorem tyG_eq (base) (g : Game) (o : GO) : tyG base g o = UNow.tyU base g o := rfl

/-- BRIDGE: with no layer-4 rows in the store, tyG is the old reader -/
theorem tyG_base (base) (g : Game) (o : GO) (h : rowsT g = []) :
    tyG base g o = UNow.baseTypeLine base g o :=
  UNow.tyU_old base g o h

/-- 315.5b: with no later type-layer rows, a face-down command card has an empty type line. -/
theorem tyG_faceDownCommand (base) (g : Game) (o : GO) (rows : rowsT g = [])
    (down : blankCommandCard g o = true) : tyG base g o = ⟨0, false, []⟩ := by
  simp [tyG_base base g o rows, UNow.baseTypeLine, down]

theorem tyG_old (base) (g : Game) (o : GO) (h : rowsT g = [])
    (shown : blankCommandCard g o = false) :
    tyG base g o = tyOld base g (keyT g o) := by
  simp [tyG_base base g o h, UNow.baseTypeLine, shown]


/-- BRIDGE: no layer-4 rows and o is not a copy / not face down: the old reader -/
theorem tyG_old_plain (base) (g : Game) (o : GO) (h : rowsT g = []) (hl : l1Hit g o.p.id = false) : tyG base g o = tyOld base g o := by
  have faceUp : downNow g o.p.id = false := by
    simpa [l1Hit, downNow] using (Bool.or_eq_false_iff.mp hl).2
  rw [tyG_old base g o h (by simp [blankCommandCard, faceUp]), keyT_plain g o hl]

theorem tyG_default (base) (g : Game) (o : GO) (h : g.teffAP = []) (hx : g.ext 20 = []) (hr : rowsT g = []) (hl : l1Hit g o.p.id = false) : tyG base g o = tyD base (g.teffs.map teOf) g o := by
  rw [tyG_old_plain base g o hr hl, tyOld_default base g o h hx]

/-- recomputing layers 4+7 with ANY layer-4 rule never changes what tyG reads -/
theorem tyG_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) :
    tyG base (lay typeOf ty pt g) (layo typeOf ty pt g o) = tyG base g o := by
  have := congrFun (UNow.tsV_lay typeOf ty pt base g o) o.p.id
  show (UNow.uNow base _ _ (layo typeOf ty pt g o).p.id).ty = _
  rw [layo_id]; exact congrArg TS.ty this

theorem tyG_stable (typeOf) (base) (pt : Game → GO → Nat × Int) : TyStable typeOf (tyG base) pt :=
  fun g o => tyG_lay typeOf (tyG base) base pt g o

/-- THE LOOP'S LAYER-4 READER: the type projection of the one pass with the game's own printed-type table
(Game.tbase), so layer 4 and every other layer's selectors read the same pass -/
def tyGT : Game → GO → TyV := fun g o => tyG g.tbase g o

theorem tyGT_stable (typeOf) (pt : Game → GO → Nat × Int) : TyStable typeOf tyGT pt :=
  fun g o => tyG_lay typeOf tyGT g.tbase pt g o
/-- an effect that makes object i gain/become types from now on (611.2 lasting effect) -/
theorem keyT_id (g : Game) (x : GO) : (keyT g x).p.id = x.p.id := rfl
theorem l1_teffs (g : Game) (t) (s : Perm) : l1 { g with teffs := t } s = l1 g s := by
  unfold l1 l1Hit cpNow; rw [lsAllK_congr g { g with teffs := t } rfl rfl rfl rfl rfl]; rfl
theorem impE_keyT_nil (base) (g : Game) (o : GO) (h : impE base g o = []) : impE base g (keyT g o) = [] := by
  revert h; unfold impE impPaid; simp only [keyT]; split <;> simp_all

theorem keyT_teffs (g : Game) (t) (x : GO) : keyT { g with teffs := t } x = keyT g x := by
  unfold keyT l1k; rw [show erG { g with teffs := t } = { erG g with teffs := t } from rfl, l1_teffs]

private theorem rowsT_teffs (g : Game) (t : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) :
    rowsT { g with teffs := t } = rowsT g := by
  have same : stationTypeRows { g with teffs := t } = stationTypeRows g := by
    have forms : stationForms { g with teffs := t } = stationForms g := rfl
    unfold stationTypeRows
    rw [forms]
    cases stationForms g with
    | nil => rfl
    | cons form rest =>
      change g.objs.filterMap (stationTypeRow (form :: rest) { g with teffs := t }) =
        g.objs.filterMap (stationTypeRow (form :: rest) g)
      congr 1
  unfold rowsT
  rw [same] <;> rfl

def addTE (t : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) (g : Game) : Game := { g with teffs := g.teffs ++ [t] }

theorem μ_addTE (t) (g : Game) : μ (addTE t g) = μ g := rfl

/-- 205.1a: a newly created "becomes a [type]" effect decides the object's types -/
theorem addTE_set (base) (g : Game) (o : GO) (c : Nat) (cr : Bool) (sb : List Nat) (e : Bool) (hr : rowsT g = [])
    (shown : blankCommandCard g o = false) :
    tyG base (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) o = ⟨c ||| ((tyG base g o).ctype &&& isMask), cr, sb⟩ := by
  have ea : apTE (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) = apTE g := rfl
  have ei : ∀ x, impE base (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) x = impE base g x := fun _ => rfl
  have updated : rowsT (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) = [] :=
    (rowsT_teffs g _).trans hr
  rw [tyG_old base (addTE _ g) o updated shown, tyG_old base g o hr shown, show keyT (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) o = keyT g o from keyT_teffs g _ o]; simp only [tyOld, ea, ei, keyT_id]; simp only [addTE, ← List.append_assoc]; simp [tyD, List.foldl_append, teOf, applyT, keyT_id]

/-- THEOREM (613.7 timestamps, GAPS 298): crew after a "becomes [types]" effect still makes the
Vehicle a creature (EffI.animate appends its own layer-4 entry) -/
theorem crew_after_set (base) (g : Game) (o : GO) (pre : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) (hr : rowsT g = [])
    (shown : blankCommandCard g o = false) :
    (tyG base { g with teffs := pre ++ [(o.p.id, false, 0, true, [], true, fun _ => false)] } o).cre = true := by
  rw [tyG_old base { g with teffs := pre ++ [(o.p.id, false, 0, true, [], true, fun _ => false)] } o ((rowsT_teffs g _).trans hr) shown, keyT_teffs]; simp only [tyOld, keyT_id, ← List.append_assoc]; simp [tyD, List.foldl_append, teOf, applyT, keyT_id]

end CR.Gm
