import CR.LayerStore
/-!
# W1c K07: layer 7 on the machine through the store (LayerStore.ptStore, tag 41)

Schemas, quantified over every game, object, printed P/T and store: a resolved 7c effect ("gets
+a/+b", doubling, tripling) changes the layered P/T by exactly its amount whatever the timestamps of
the other 7c effects (613.4c: modifications commute), counters included (613.4c); base P/T
(208.4b) is the value after 7a and 7b only, untouched by 7c/7d effects and counters; with no effects
a permanent has its printed numbers plus counters (302.4c); "until end of turn" rows end with the
cleanup (514.2) and others stay (611.2a); the affected object is fixed when the effect is created
(611.2c). Value theorems are for games with no static P/T abilities (`sab = fun _ => []`, so the
613.8 dependency rule is the timestamp rule, PTDepend.ptD_nil); the rule itself takes any `sab`.
-/
namespace CR.CovW1c_K07
open CR CR.Gm CR.GameValid CR.PTDepend CR.PTLock CR.PTLayered CR.PTStatic CR.LayerStore

/-- the resolved effects of layer L on object id i, in store order -/
def on (ds : List DEff) (L : Layer) (i : Nat) : List (CEff (Int × Int)) :=
  (((live ds).filter (·.2.layer == L)).filter (·.1 == i)).map (·.2)

/-- f is a translation by d (a 7c modification) -/
def Tr (e : CEff (Int × Int)) (d : Int × Int) : Prop := ∀ c : Int × Int, e.f c = (c.1 + d.1, c.2 + d.2)

theorem fm_nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem stageK_nil (ds : List DEff) (E : Game) (L : Layer) (rs) (r : GO → Int × Int) (o : GO) :
    stageK (fun _ => []) ds E L rs r o = chars (r o) (on ds L o.p.id) := by
  simp [stageK, effsK, lockedEffs, cdaZ, on, fm_nil, List.filter_filter, Bool.and_comm, abNow_nil]

/-- with no static P/T abilities the staged rule is: 7a, 7b, 7c then counters, 7d, each a fold -/
def layered (base : Nat → Int × Int) (ds : List DEff) (o : GO) : Int × Int :=
  let i := o.p.id
  let p2 := chars (chars (base i) (on ds .ptCDA i)) (on ds .ptSet i)
  let p3 := chars p2 (on ds .ptMod i)
  let c : Int := (o.p.plus : Int) - o.p.minus
  chars (p3.1 + c, p3.2 + c) (on ds .ptSwitch i)

theorem stageD_nil (ds : List DEff) (E : Game) (L : Layer) (rs) (r : GO → Int × Int) (o : GO) :
    stageD (fun _ => []) ds E L rs r o = chars (r o) (on ds L o.p.id) := by
  rw [stageD_blind (fun _ => []) PTDepend.blind_nil]; exact stageK_nil ds E L _ r o

theorem rDep_nil (base : Nat → Int × Int) (ds : List DEff) (E : Game) (o : GO) :
    rDep base (fun _ => []) ds E o = layered base ds o := by
  simp only [rDep, memo_eq, stageD_nil, ctrAdd, layered]

theorem foldl_perm {l1 l2 : List (CEff (Int × Int))} (p : l1.Perm l2)
    (hc : ∀ x ∈ l1, ∀ y ∈ l1, ∀ c, y.f (x.f c) = x.f (y.f c)) (r : Int × Int) :
    l1.foldl (fun c e => e.f c) r = l2.foldl (fun c e => e.f c) r := by
  induction p generalizing r with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _
  | swap x y l =>
    simp only [List.foldl_cons]
    rw [hc y (by simp) x (by simp)]
  | trans p1 _ ih1 ih2 =>
    exact (ih1 hc r).trans (ih2 (fun a ha b hb => hc a (p1.mem_iff.mpr ha) b (p1.mem_iff.mpr hb)) r)

theorem tr_comm {x y : CEff (Int × Int)} {dx dy : Int × Int} (hx : Tr x dx) (hy : Tr y dy) (c : Int × Int) :
    y.f (x.f c) = x.f (y.f c) := by
  rw [hx, hy, hx, hy]; simp only [Prod.mk.injEq]; constructor <;> omega

/-- 613.4c/613.7: in a sublayer whose effects are all modifications, the order is irrelevant: one more
modification adds exactly its amount -/
theorem chars_snoc_tr (r : Int × Int) (es : List (CEff (Int × Int))) (e : CEff (Int × Int)) (d : Int × Int)
    (hes : ∀ x ∈ es, ∃ dx, Tr x dx) (he : Tr e d) :
    chars r (es ++ [e]) = ((chars r es).1 + d.1, (chars r es).2 + d.2) := by
  have hall : ∀ x ∈ es ++ [e], ∃ dx, Tr x dx := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hes x h
    · simp at h; subst h; exact ⟨d, he⟩
  have hc : ∀ (l : List (CEff (Int × Int))), (∀ x ∈ l, ∃ dx, Tr x dx) → ∀ x ∈ l, ∀ y ∈ l, ∀ c, y.f (x.f c) = x.f (y.f c) := by
    intro l hl x hx y hy c
    obtain ⟨dx, hx'⟩ := hl x hx; obtain ⟨dy, hy'⟩ := hl y hy; exact tr_comm hx' hy' c
  unfold chars
  have p1 := order_perm (es ++ [e])
  have p2 := order_perm es
  rw [foldl_perm p1 (hc _ (fun x hx => hall x (p1.mem_iff.mp hx))) r]
  rw [foldl_perm p2 (hc _ (fun x hx => hes x (p2.mem_iff.mp hx))) r]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact he _


/-! ## the store -/

theorem on_snoc (ds : List DEff) (d : DEff) (L : Layer) (i : Nat) :
    on (ds ++ [d]) L i = on ds L i ++ (if d.eff.layer == L && d.obj == i then [d.eff] else []) := by
  unfold on live
  simp only [List.map_append, List.filter_append, List.map_cons, List.map_nil]
  cases hL : (d.eff.layer == L) <;> cases hI : (d.obj == i) <;> simp [List.filter_cons, hL, hI]

theorem effOf_mod (k a b : Int) (ts pos : Nat) (h : (LayerStore.effOf k a b ts pos).layer = .ptMod) :
    Tr (LayerStore.effOf k a b ts pos) (a, b) := by
  unfold LayerStore.effOf at h ⊢
  by_cases h0 : k = 0
  · simp [h0] at h
  · by_cases h1 : k = 1
    · intro c; simp [h0, h1]
    · simp only [h0, h1, if_false] at h
      split at h <;> (try split at h) <;> contradiction

theorem dsOf_eff (g : Game) (d : DEff) (hd : d ∈ dsOf g) : ∃ k a b ts pos, d.eff = LayerStore.effOf k a b ts pos := by
  unfold dsOf at hd
  obtain ⟨⟨l, pos⟩, _, h⟩ := List.mem_filterMap.mp hd
  unfold decodeG at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, _, _, _, rfl⟩
    · cases h
  · unfold decode at h
    split at h
    · split at h
      · cases h; exact ⟨_, _, _, _, _, rfl⟩
      · cases h
    · cases h

/-- every 7c effect alive in the game is a translation (the store has no other 7c kind; Game.pteffs are 7b) -/
theorem mod_tr (g : Game) (i : Nat) : ∀ x ∈ on (dsAll g) .ptMod i, ∃ dx, Tr x dx := by
  intro x hx
  unfold on live at hx
  simp only [List.filter_filter, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨⟨j, e⟩, ⟨⟨d, hd, hde⟩, _, hl⟩, rfl⟩ := hx
  cases hde
  rcases List.mem_append.mp hd with h | h
  · rcases List.mem_append.mp h with h | h
    · unfold dsP at h; simp only [List.mem_map] at h
      obtain ⟨_, _, rfl⟩ := h; simp at hl
    · rw [dsSticker_layer g d h] at hl
      cases hl
  · obtain ⟨k, a, b, ts, pos, he⟩ := dsOf_eff g d h
    rw [he] at hl ⊢; exact ⟨_, effOf_mod k a b ts pos hl⟩

/-- the store after a row is written -/
theorem dsAll_rowE (row : Game → List Int) (g : Game) :
    dsAll ((rowE row).run g) = dsAll g ++ (decodeG g.cleanups (lsOnBf g) (row g, (g.ext tag).length)).toList := by
  obtain ⟨he, ho, hc, hp⟩ := rowE_ext row g
  have hb : lsOnBf ((rowE row).run g) = lsOnBf g := by funext i; simp only [lsOnBf, ho]
  simp only [dsAll, dsOf, dsP, dsSticker_rowE, he, hc, hp, hb, List.zipIdx_append, List.filterMap_append, List.append_assoc]
  congr 2
  cases h : decodeG g.cleanups (lsOnBf g) (row g, (g.ext tag).length) <;> simp [List.zipIdx, h]

/-- the effect a modification row becomes -/
def modD (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) : DEff :=
  { obj := t g, eff := LayerStore.effOf 1 (a g) (b g) g.fresh (g.ext tag).length, dur := if eot then .eot else .forever }

theorem decode_mod (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) :
    decode g.cleanups (mkRow 1 t a b eot g, (g.ext tag).length) = some (modD t a b eot g) := by
  cases eot <;> simp [decode, mkRow, liveRow, modD]

theorem dsAll_modE (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) :
    dsAll ((modE t a b eot).run g) = dsAll g ++ [modD t a b eot g] := by
  unfold modE; rw [dsAll_rowE, decodeG_old _ _ _ (by simp [mkRow]), decode_mod]; rfl

/-- SCHEMA (613.4c, 613.7, 611.3a): when "t gets +a/+b" resolves, the layered power and toughness of
t (an Int pair: layers 7a-7d, counters in 7c) change by exactly a and b, whatever other modifications,
setting effects, CDAs and counters it has and whatever their timestamps, as long as no switch (7d) is
applied to it; nothing else about the game's objects changes -/
theorem modE_pt (base : Nat → Int × Int) (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) (o : GO)
    (hi : o.p.id = t g) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((modE t a b eot).run g) o =
      ((ptI base (fun _ => []) g o).1 + a g, (ptI base (fun _ => []) g o).2 + b g) ∧
    ((modE t a b eot).run g).objs = g.objs := by
  refine ⟨?_, (rowE_ext _ g).2.1⟩
  unfold ptI; rw [rDep_nil, rDep_nil, dsAll_modE]
  have hl : (modD t a b eot g).eff.layer = .ptMod := by simp [modD, LayerStore.effOf]
  have ho : (modD t a b eot g).obj = o.p.id := by simp [modD, hi]
  have hT : Tr (modD t a b eot g).eff (a g, b g) := effOf_mod 1 _ _ _ _ hl
  have e1 : on (dsAll g ++ [modD t a b eot g]) .ptCDA o.p.id = on (dsAll g) .ptCDA o.p.id := by
    rw [on_snoc, hl]; simp
  have e2 : on (dsAll g ++ [modD t a b eot g]) .ptSet o.p.id = on (dsAll g) .ptSet o.p.id := by
    rw [on_snoc, hl]; simp
  have e3 : on (dsAll g ++ [modD t a b eot g]) .ptMod o.p.id = on (dsAll g) .ptMod o.p.id ++ [(modD t a b eot g).eff] := by
    rw [on_snoc, hl, ho]; simp
  have e4 : on (dsAll g ++ [modD t a b eot g]) .ptSwitch o.p.id = [] := by
    rw [on_snoc, hl, hsw]; simp
  have hid : (eraseO o).p.id = o.p.id := rfl
  have hpl : (eraseO o).p.plus = o.p.plus := rfl
  have hmi : (eraseO o).p.minus = o.p.minus := rfl
  unfold layered
  simp only [hid, hpl, hmi, e1, e2, e3, e4, hsw, chars_nil]
  rw [chars_snoc_tr _ _ _ _ (mod_tr g o.p.id) hT]
  simp only [Prod.mk.injEq]; constructor <;> omega

/-! ## doubling and tripling (701.10, 701.11) -/

theorem find_id {g : Game} {t : Nat} {o : GO} (hf : g.objs.find? (·.p.id == t) = some o) : o.p.id = t := by
  have := List.find?_some hf; simpa using this

/-- SCHEMA (701.10a/b/c): doubling t's power is a 7c modification by the power t has as the effect
resolves: afterwards its power is exactly twice that value, for positive and negative power alike
(negative: it "gets -X" with X the distance from 0), and its toughness is unchanged -/
theorem double_pt (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((doubleE base (fun _ => []) t true false eot).run g) o =
      (2 * (ptI base (fun _ => []) g o).1, (ptI base (fun _ => []) g o).2) := by
  unfold doubleE
  rw [(modE_pt base t _ _ eot g o (find_id hf) hsw).1]
  simp only [hf, Option.map_some, Option.getD_some, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq]
  constructor <;> omega

/-- 701.10c in its own words: a negative power p becomes p - (0 - p) (it gets -X, X = 0 - p) -/
theorem double_neg (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = [])
    (hn : (ptI base (fun _ => []) g o).1 < 0) :
    (ptI base (fun _ => []) ((doubleE base (fun _ => []) t true false eot).run g) o).1 =
      (ptI base (fun _ => []) g o).1 - (0 - (ptI base (fun _ => []) g o).1) ∧
    (ptI base (fun _ => []) ((doubleE base (fun _ => []) t true false eot).run g) o).1 < (ptI base (fun _ => []) g o).1 := by
  rw [double_pt base t eot g o hf hsw]; constructor <;> simp only <;> omega

/-- doubling toughness: the same in the toughness slot -/
theorem double_tough (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((doubleE base (fun _ => []) t false true eot).run g) o =
      ((ptI base (fun _ => []) g o).1, 2 * (ptI base (fun _ => []) g o).2) := by
  unfold doubleE
  rw [(modE_pt base t _ _ eot g o (find_id hf) hsw).1]
  simp only [hf, Option.map_some, Option.getD_some, if_true, Bool.false_eq_true, if_false, Prod.mk.injEq]
  constructor <;> omega

/-- SCHEMA (701.11a/b/c): tripling is a 7c modification by twice the current value: afterwards three
times that value (negative values included: it gets -X with X twice the distance from 0) -/
theorem triple_pt (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((tripleE base (fun _ => []) t true true eot).run g) o =
      (3 * (ptI base (fun _ => []) g o).1, 3 * (ptI base (fun _ => []) g o).2) := by
  unfold tripleE
  rw [(modE_pt base t _ _ eot g o (find_id hf) hsw).1]
  simp only [hf, Option.map_some, Option.getD_some, if_true, Prod.mk.injEq]
  constructor <;> omega

/-! ## base power and toughness, printed values, durations -/

/-- 208.4b: base power/toughness = after characteristic-defining (7a) and setting (7b) effects only -/
def baseI (base : Nat → Int × Int) (g : Game) (o : GO) : Int × Int :=
  chars (chars (base o.p.id) (on (dsAll g) .ptCDA o.p.id)) (on (dsAll g) .ptSet o.p.id)

/-- SCHEMA (208.4a/208.4b/613.4c): a modification changes the P/T but not the base P/T; the P/T is
7d(base P/T, then 7c modifications, then counters) -/
theorem modE_base (base : Nat → Int × Int) (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) (o : GO) :
    baseI base ((modE t a b eot).run g) o = baseI base g o ∧
    ptI base (fun _ => []) g o =
      chars ((chars (baseI base g o) (on (dsAll g) .ptMod o.p.id)).1 + ((o.p.plus : Int) - o.p.minus),
             (chars (baseI base g o) (on (dsAll g) .ptMod o.p.id)).2 + ((o.p.plus : Int) - o.p.minus))
        (on (dsAll g) .ptSwitch o.p.id) := by
  have hl : (modD t a b eot g).eff.layer = .ptMod := by simp [modD, LayerStore.effOf]
  constructor
  · unfold baseI; rw [dsAll_modE, on_snoc, on_snoc, hl]; simp
  · unfold ptI; rw [rDep_nil]; rfl

/-- SCHEMA (302.4c/613.4c): P/T start from the printed numbers; with no live effect on the object, its
P/T are the printed ones plus its plus-one and minus-one counters -/
theorem printed_start (base : Nat → Int × Int) (g : Game) (o : GO)
    (h : ∀ L, on (dsAll g) L o.p.id = []) :
    ptI base (fun _ => []) g o = ((base o.p.id).1 + ((o.p.plus : Int) - o.p.minus), (base o.p.id).2 + ((o.p.plus : Int) - o.p.minus)) := by
  unfold ptI; rw [rDep_nil]; unfold layered
  have hid : (eraseO o).p.id = o.p.id := rfl
  simp only [hid, h, chars_nil]; rfl

/-- 514.2: an "until end of turn" row ends at the cleanup; a row with no stated end stays (611.2a) -/
theorem modE_cleanup (t : Game → Nat) (a b : Game → Int) (g : Game) :
    dsOf (cleanupG ((modE t a b true).run g)) = dsOf (cleanupG g) ∧
    dsOf (cleanupG ((modE t a b false).run g)) = dsOf (cleanupG g) ++
      [{ obj := t g, eff := LayerStore.effOf 1 (a g) (b g) g.fresh (g.ext tag).length, dur := .forever }] := by
  obtain ⟨he1, ho1, -, -⟩ := rowE_ext (mkRow 1 t a b true) g
  obtain ⟨he2, ho2, -, -⟩ := rowE_ext (mkRow 1 t a b false) g
  have hb1 : lsOnBf (cleanupG ((modE t a b true).run g)) = lsOnBf (cleanupG g) := by
    funext i; simp only [lsOnBf, cleanupG]; unfold modE; rw [ho1]
  have hb2 : lsOnBf (cleanupG ((modE t a b false).run g)) = lsOnBf (cleanupG g) := by
    funext i; simp only [lsOnBf, cleanupG]; unfold modE; rw [ho2]
  constructor
  · show ((cleanupG ((modE t a b true).run g)).ext tag).zipIdx.filterMap (decodeG (g.cleanups + 1) (lsOnBf (cleanupG ((modE t a b true).run g)))) = (g.ext tag).zipIdx.filterMap (decodeG (g.cleanups + 1) (lsOnBf (cleanupG g)))
    have : (cleanupG ((modE t a b true).run g)).ext tag = g.ext tag ++ [mkRow 1 t a b true g] := he1
    rw [this, hb1, List.zipIdx_append, List.filterMap_append]
    simp [List.zipIdx, decodeG, decode, mkRow, liveRow]; omega
  · show ((cleanupG ((modE t a b false).run g)).ext tag).zipIdx.filterMap (decodeG (g.cleanups + 1) (lsOnBf (cleanupG ((modE t a b false).run g)))) = (g.ext tag).zipIdx.filterMap (decodeG (g.cleanups + 1) (lsOnBf (cleanupG g))) ++ _
    have : (cleanupG ((modE t a b false).run g)).ext tag = g.ext tag ++ [mkRow 1 t a b false g] := he2
    rw [this, hb2, List.zipIdx_append, List.filterMap_append]
    simp [List.zipIdx, decodeG, decode, mkRow, liveRow]


/-- SCHEMA (701.10a): doubling creates a MODIFYING effect, not a setting one: the base power/toughness
(7a/7b) is unchanged while the power becomes twice its value -/
theorem double_mod_not_set (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    baseI base ((doubleE base (fun _ => []) t true false eot).run g) o = baseI base g o ∧
    (ptI base (fun _ => []) ((doubleE base (fun _ => []) t true false eot).run g) o).1 = 2 * (ptI base (fun _ => []) g o).1 := by
  refine ⟨(modE_base base t _ _ eot g o).1, ?_⟩
  rw [double_pt base t eot g o hf hsw]

/-- SCHEMA (701.11a): tripling likewise modifies (base P/T unchanged) -/
theorem triple_mod_not_set (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = []) :
    baseI base ((tripleE base (fun _ => []) t true true eot).run g) o = baseI base g o ∧
    ptI base (fun _ => []) ((tripleE base (fun _ => []) t true true eot).run g) o =
      (3 * (ptI base (fun _ => []) g o).1, 3 * (ptI base (fun _ => []) g o).2) :=
  ⟨(modE_base base t _ _ eot g o).1, triple_pt base t eot g o hf hsw⟩

/-- 701.11c in its own words: a negative value v becomes v - 2 * (0 - v) (it gets -X, X twice the
distance from 0) -/
theorem triple_neg (base : Nat → Int × Int) (t : Game → Nat) (eot : Bool) (g : Game) (o : GO)
    (hf : g.objs.find? (·.p.id == t g) = some o) (hsw : on (dsAll g) .ptSwitch o.p.id = [])
    (hn : (ptI base (fun _ => []) g o).1 < 0) :
    (ptI base (fun _ => []) ((tripleE base (fun _ => []) t true true eot).run g) o).1 =
      (ptI base (fun _ => []) g o).1 - 2 * (0 - (ptI base (fun _ => []) g o).1) ∧
    (ptI base (fun _ => []) ((tripleE base (fun _ => []) t true true eot).run g) o).1 < (ptI base (fun _ => []) g o).1 := by
  rw [triple_pt base t eot g o hf hsw]; constructor <;> simp only <;> omega

end CR.CovW1c_K07
