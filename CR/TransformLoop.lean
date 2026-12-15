import CR.FaceDownLayers
import CR.FaceDownLoop
import CR.Transform
import CR.TextChange
/-!
# 701.27/701.28/712.8 transform and convert, 612 text changes, on the loop's Game (R27, GAPS 331)

Two records in the real `Game`, written by bookkeeping effects of the loop (`EffI.book`: no object,
player or effect list touched) and read by the layer functions:
* `Game.tback` (id, times turned over): the permanents whose BACK face is up (712.8). Transforming
  (701.27a) and converting (701.28a) turn the permanent over: `turnOverG`, effect `transformE can i`
  where `can` is the card data of 701.27d/701.28c (a double-faced card whose other face is not an
  instant/sorcery, no "can't transform" effect)
  - 701.27c/701.28b same object: no object changes, no zone change, no event (tr_objs, tr_evs),
    so every effect on it keeps applying (701.27f) and nothing "enters"
  - 701.27d/701.28c: an object that can't be turned over is untouched (tr_cant)
  - transforming twice turns it back (tr_twice); the count of turns is kept (701.27g, "transforms
    into" watchers; Transform.guarded)
  - 712.8 / 613.2: the base P/T is the up face's (card data `back` by card name), later layer-7b
    setting effects still apply on top: the WG P/T rule `ptTF` (tf_back, tf_front, tf_set_wins)
* `Game.txt` (id, use code, word a, word b): 612 text-changing effects in timestamp order, the
  layer-3 step (613.1c): `wordNow g i u w` is word w (used as u) of object i after all of them, in
  timestamp order (txt_seq: exactly TextChange.chW applied effect after effect, the standalone
  rule machine), other objects and other uses untouched (txt_other_obj, txt_other_use)
-/
namespace CR.TransformLoop
open CR CR.Gm CR.GameValid CR.PTRuntime CR.FaceDownLayers

/-! ## 712.8 the up face record -/

def backUp (g : Game) (i : Nat) : Bool := g.tback.any (·.1 == i)

/-- 701.27a/701.28a: turn permanent i over (front -> back, back -> front) if it can be (701.27d) -/
def turnOverG (can : Bool) (g : Game) (i : Nat) : Game :=
  if !can then g
  else if backUp g i then { g with tback := g.tback.filter (·.1 != i) }
  else { g with tback := (i, 1) :: g.tback }

@[simp] theorem turnOverG_fresh (can : Bool) (g : Game) (i : Nat) :
    (turnOverG can g i).fresh = g.fresh := by
  unfold turnOverG
  split
  · rfl
  · split <;> rfl

theorem turnOverG_book (can : Game → Nat → Bool) (i : Nat) : BookOnly (fun g => turnOverG (can g i) g i) := by
  intro g; dsimp only
  unfold turnOverG; split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def dayboundFlag : Nat := 256
def nightboundFlag : Nat := 257

/-- Read the bound ability from the permanent's current layer-6 keywords. -/
def dayNightTransformLocked (g : Game) (id : Nat) : Bool :=
  (findBf g id).any fun o =>
    (kwP6 g o).any fun keyword => keyword.1 == dayboundFlag || keyword.1 == nightboundFlag

/-- A face-down permanent cannot turn over. Daybound and nightbound
also prohibit ordinary transform instructions. -/
def canTurnOver (can : Game → Nat → Bool) (g : Game) (i : Nat) (converted : Bool := false) : Bool :=
  can g i && (faceTurnPermitted g i && (converted || !dayNightTransformLocked g i))

/-- Set a prohibition for this object identity, either through cleanup or
for as long as this incarnation stays on the battlefield. -/
def forbidFaceTurn (id : Nat) (eot : Bool := true) : EffI :=
  .book (fun g =>
    let ending : Int := if eot then (g.cleanups : Int) else -1
    { g with ext := fun tag =>
        if tag = faceTurnRestrictionTag then g.ext tag ++ [[(id : Int), ending]]
        else g.ext tag }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem forbidFaceTurn_applies (id : Nat) (eot : Bool) (g : Game) :
    faceTurnPermitted ((forbidFaceTurn id eot).run g) id = false := by
  cases eot <;> simp [forbidFaceTurn, EffI.run, faceTurnPermitted, faceTurnForbidden, lsLive, List.any_append]

/-- the loop's effect "transform / convert permanent i"; `can` = card data (701.27d, 701.28c) -/
def transformE (can : Game → Nat → Bool) (i : Nat) : EffI :=
  .book (fun g => turnOverG (canTurnOver can g i) g i) (turnOverG_book (canTurnOver can) i)

theorem tr_run (can : Game → Nat → Bool) (i : Nat) (g : Game) :
    (transformE can i).run g = turnOverG (canTurnOver can g i) g i := rfl

/-- THEOREM (701.27c, 701.28b, 701.27f): same object, no zone change, no event -/
theorem tr_objs (can i) (g : Game) : ((transformE can i).run g).objs = g.objs ∧
    ((transformE can i).run g).evs = g.evs ∧ ((transformE can i).run g).fresh = g.fresh := by
  rw [tr_run]; unfold turnOverG; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-- THEOREM (701.27d/701.28c): a permanent that can't transform is untouched -/
theorem tr_cant (can i) (g : Game) (h : can g i = false) : (transformE can i).run g = g := by
  rw [tr_run]; simp [turnOverG, canTurnOver, h]

/-- THEOREM (701.27a, 712.8): a front-up permanent that can transform has its back face up after -/
theorem tr_to_back (can i) (g : Game) (hc : can g i = true) (hu : faceTurnPermitted g i = true) (bound : dayNightTransformLocked g i = false) (hf : backUp g i = false) :
    backUp ((transformE can i).run g) i = true := by
  rw [tr_run]; unfold turnOverG; rw [if_neg (by simp [canTurnOver, hc, hu, bound]), if_neg (by simp [hf])]; simp [backUp]

/-- THEOREM (701.27a): a back-up permanent transforms to its front face -/
theorem tr_to_front (can i) (g : Game) (hc : can g i = true) (hu : faceTurnPermitted g i = true) (bound : dayNightTransformLocked g i = false) (hb : backUp g i = true) :
    backUp ((transformE can i).run g) i = false := by
  rw [tr_run]; unfold turnOverG; rw [if_neg (by simp [canTurnOver, hc, hu, bound]), if_pos hb]; simp [backUp]

@[simp] theorem tr_downNow (can i) (g : Game) (j : Nat) :
    downNow ((transformE can i).run g) j = downNow g j := by
  rw [tr_run]
  unfold turnOverG
  split
  · rfl
  · split <;> rfl

@[simp] theorem tr_faceTurnPermitted (can i) (g : Game) (j : Nat) :
    faceTurnPermitted ((transformE can i).run g) j = faceTurnPermitted g j := by
  rw [tr_run]
  unfold turnOverG
  split
  · rfl
  · split <;> rfl

/-- Transforming a face-up permanent twice restores its original face. -/
theorem tr_twice (can i) (g : Game) (hc : ∀ g', can g' i = true) (hu : faceTurnPermitted g i = true)
    (bound : ∀ g', dayNightTransformLocked g' i = false) :
    backUp ((transformE can i).run ((transformE can i).run g)) i = backUp g i := by
  have staysUp : faceTurnPermitted ((transformE can i).run g) i = true := by simp [hu]
  cases hb : backUp g i
  · exact tr_to_front can i _ (hc _) staysUp (bound _) (tr_to_back can i g (hc _) hu (bound _) hb)
  · have h1 := tr_to_front can i g (hc _) hu (bound _) hb
    exact tr_to_back can i _ (hc _) staysUp (bound _) h1

/-- other permanents keep their faces -/
theorem tr_other (can i j) (g : Game) (h : j ≠ i) : backUp ((transformE can i).run g) j = backUp g j := by
  rw [tr_run]; unfold turnOverG; split
  · rfl
  · split
    · simp only [backUp, List.any_filter]
      congr 1; funext x; by_cases hx : x.1 = j
      · have : x.1 ≠ i := by omega
        simp [hx, h]
      · simp [hx]
    · simp only [backUp, List.any_cons]
      have : (i == j) = false := by simp; omega
      simp [this]

/-- the standalone machine (CR/Transform) agrees: turning over swaps the up face -/
theorem tr_matches (p : Transform.P) (h : Transform.can p = true) : (Transform.turnOver p).up = p.up.other :=
  Transform.turnOver_up p h

/-! ## 712.8 + 613.2/613.4b: the P/T layer reads the up face -/

/-- P/T rule: latest P/T-setting effect, else the back face's printed P/T (card data, by card name)
when the back face is up, else the object's own values -/
def ptTF (back : Nat → Option (Int × Int)) : Game → GO → Nat × Int := fun g o =>
  match lastSet g o.p.id with
  | some v => (v.1.toNat, v.2)
  | none =>
    if backUp g o.p.id then
      match back o.p.name with
      | some b => (b.1.toNat, b.2)
      | none => ptCre g o
    else ptCre g o

/-- THEOREM (712.8): a back-up permanent with no P/T-setting effect has its back face's P/T -/
theorem tf_back (back) (g : Game) (o : GO) (b : Int × Int) (hb : backUp g o.p.id = true)
    (hn : back o.p.name = some b) (hl : lastSet g o.p.id = none) : ptTF back g o = (b.1.toNat, b.2) := by
  simp [ptTF, hl, hb, hn]

/-- THEOREM (712.8): front face up: exactly the runtime rule of PTRuntime -/
theorem tf_front (back) (g : Game) (o : GO) (hf : backUp g o.p.id = false) : ptTF back g o = ptG g o := by
  unfold ptTF ptG; cases lastSet g o.p.id <;> simp [hf]

/-- THEOREM (613.4b, 701.27f): a P/T-setting effect keeps applying through a transform -/
theorem tf_set_wins (back) (g : Game) (o : GO) (v : Int × Int) (hl : lastSet g o.p.id = some v) :
    ptTF back g o = (v.1.toNat, v.2) := by simp [ptTF, hl]

/-! ## 612 / 613.1c layer 3: text-changing effects on the Game -/

def useCode : TextChange.Use → Nat
  | .color => 0 | .landType => 1 | .creatureType => 2 | .otherSub => 3 | .plain => 4

/-- 612.2: the loop's effect "change the text of object i: word a used as u becomes b" -/
def txtE (i : Nat) (u : TextChange.Use) (a b : Nat) : EffI :=
  .book (fun g => { g with txt := g.txt ++ [(i, useCode u, a, b)] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- one recorded change applied to a word of object i (TextChange.chW on the loop's record) -/
def stepW (i : Nat) (w : TextChange.Word) (e : Nat × Nat × Nat × Nat) : TextChange.Word :=
  if e.1 == i && e.2.1 == useCode w.use && e.2.2.1 == w.v then { w with v := e.2.2.2 } else w

/-- 613.1c: word w of object i after every recorded text-changing effect (Game.txt), in timestamp order
(the pre-store part of layer 3) -/
def wordOld (g : Game) (i : Nat) (w : TextChange.Word) : TextChange.Word := g.txt.foldl (stepW i) w

/-- the store's layer-3 rows (rank 3 of tag 69): `[obj, 3, use, a, b, ts, end, cda, src]`: word a used as `use`
becomes b on object obj (obj < 0: every battlefield object); cda / src as for Game.lsRowN (613.3, 604.2/604.3) -/
def txtRow (g : Game) : List Int → Option (LayerMap.Row TextChange.Word)
  | obj :: r :: u :: a :: b :: ts :: st :: cda :: src :: _ =>
    if r == 3 && lsLive g st then
      some ⟨.text, obj, ts.toNat, cda != 0, cda != 0 || lsOnBf g src.toNat, lsOnBf g, fun _ => true,
        fun w => if useCode w.use == u.toNat && w.v == a.toNat then { w with v := b.toNat } else w, src == 0⟩
    else none
  | _ => none

def txtRows (g : Game) : List (LayerMap.Row TextChange.Word) := (g.ext lsTag).filterMap (txtRow g)

/-- object i's own recorded text changes as layer-3 effects (list order = timestamp order) -/
def txtEffs (g : Game) (i : Nat) : List (CEff TextChange.Word) :=
  (g.txt.filter (·.1 == i)).map fun e => ⟨.text, 0, 0, 0, fun w => stepW i w e⟩

/-- 613.1c layer 3 NOW: the general map pass (613.3 CDA-first, 613.8 dependency) over i's recorded text
changes and the store's layer-3 rows -/
def wordNow (g : Game) (i : Nat) (w : TextChange.Word) : TextChange.Word :=
  LayerMap.pass (objIds g) (fun _ => w) i (txtEffs g i) (txtRows g) i

/-- Layer 3 reads an object's rules text and type words independently of abilities
granted by other effects. The base text is supplied by the card or token definition. -/
def textNow (g : Game) (i : Nat) (base : TextChange.Txt) : TextChange.Txt :=
  { base with body := base.body.map (wordNow g i) }

theorem textNow_granted (g : Game) (i : Nat) (base : TextChange.Txt) :
    (textNow g i base).granted = base.granted := rfl

theorem txtEffs_fold (i : Nat) : ∀ (l : List (Nat × Nat × Nat × Nat)) (w : TextChange.Word),
    ((l.filter (·.1 == i)).map (fun e => (⟨.text, 0, 0, 0, fun w => stepW i w e⟩ : CEff TextChange.Word))).foldl
      (fun c e => e.f c) w = l.foldl (stepW i) w
  | [], _ => rfl
  | e :: l, w => by
    by_cases h : e.1 == i
    · simp only [List.filter_cons, h, if_true, List.map_cons, List.foldl_cons]; exact txtEffs_fold i l _
    · have hs : stepW i w e = w := by simp [stepW, h]
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, List.foldl_cons, hs]; exact txtEffs_fold i l w

/-- BRIDGE: with no layer-3 store rows, wordNow is the old fold -/
theorem wordNow_old (g : Game) (i : Nat) (w : TextChange.Word) (h : txtRows g = []) : wordNow g i w = wordOld g i w := by
  unfold wordNow; rw [h, LayerMap.pass_nil]; unfold chars order txtEffs wordOld
  rw [List.mergeSort_of_pairwise]
  · exact txtEffs_fold i g.txt w
  · have hm : ∀ a ∈ (g.txt.filter (·.1 == i)).map (fun e => (⟨.text, 0, 0, 0, fun w => stepW i w e⟩ : CEff TextChange.Word)),
        a.layer = .text ∧ a.ts = 0 ∧ a.ap = 0 ∧ a.pos = 0 := by
      intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact ⟨rfl, rfl, rfl, rfl⟩
    apply List.Pairwise.imp_of_mem _ (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    intro a b ha hb _; obtain ⟨h1, h2, h3, h4⟩ := hm a ha; obtain ⟨h5, h6, h7, h8⟩ := hm b hb
    simp [before, h1, h2, h3, h4, h5, h6, h7, h8]

/-- THEOREM (613.3 on layer 3): a characteristic-defining text row applies before an older non-CDA one -/
theorem txt_cda_first (g : Game) (i : Nat) (w : TextChange.Word) (n c : LayerMap.Row TextChange.Word)
    (hr : txtRows g = [n, c]) (ht : g.txt.filter (·.1 == i) = []) (hl : n.layer = c.layer)
    (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    wordNow g i w = n.g (c.g (fun _ => w)) i := by
  unfold wordNow; rw [hr]; unfold txtEffs; rw [ht, List.map_nil, LayerMap.cda_first _ _ _ n c hl hn hc hts]

theorem useCode_inj (u v : TextChange.Use) (h : useCode u = useCode v) : u = v := by
  cases u <;> cases v <;> simp_all [useCode]

/-- THEOREM (612.2 on the loop): a recorded change is exactly the standalone rule's chW -/
theorem stepW_chW (i : Nat) (w : TextChange.Word) (u : TextChange.Use) (a b : Nat) :
    stepW i w (i, useCode u, a, b) = TextChange.chW u a b w := by
  unfold stepW TextChange.chW
  by_cases hu : w.use = u <;> by_cases ha : w.v = a
  · subst hu; subst ha; simp
  · have : (a == w.v) = false := by simp; omega
    simp [hu, ha, this]
  · have : (useCode u == useCode w.use) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; exact hu (useCode_inj _ _ h).symm
    simp [hu, this]
  · have : (useCode u == useCode w.use) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; exact hu (useCode_inj _ _ h).symm
    simp [hu, this]

/-- THEOREM (613.1c, 613.7): a new text change applies after all earlier ones (timestamp order) -/
theorem txt_seq (g : Game) (i : Nat) (u : TextChange.Use) (a b : Nat) (w : TextChange.Word) (hr : txtRows g = []) :
    wordNow ((txtE i u a b).run g) i w = TextChange.chW u a b (wordNow g i w) := by
  rw [wordNow_old ((txtE i u a b).run g) i w hr, wordNow_old g i w hr]; show (g.txt ++ [(i, useCode u, a, b)]).foldl (stepW i) w = _
  rw [List.foldl_append]; exact stepW_chW i _ u a b

/-- The recorded single-object effect changes a word in the supplied base text
whether the object uses a card definition or a token definition. -/
theorem textNow_change (g : Game) (o : GO) (base : TextChange.Txt)
    (u : TextChange.Use) (a b : Nat) (hr : txtRows g = []) :
    textNow ((txtE o.p.id u a b).run g) o.p.id base =
      TextChange.change u a b (textNow g o.p.id base) := by
  unfold textNow TextChange.change
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  exact txt_seq g o.p.id u a b w hr

/-- THEOREM (612.2): a change to object i does not touch any other object's words -/
theorem txt_other_obj (g : Game) (i j : Nat) (u : TextChange.Use) (a b : Nat) (w : TextChange.Word) (h : j ≠ i) (hr : txtRows g = []) :
    wordNow ((txtE i u a b).run g) j w = wordNow g j w := by
  rw [wordNow_old ((txtE i u a b).run g) j w hr, wordNow_old g j w hr]; show (g.txt ++ [(i, useCode u, a, b)]).foldl (stepW j) w = _
  rw [List.foldl_append]
  have : (i == j) = false := by simp; omega
  simp [stepW, this, wordOld]

/-- THEOREM (612.2): words used another way are untouched -/
theorem txt_other_use (g : Game) (i : Nat) (u : TextChange.Use) (a b : Nat) (w : TextChange.Word) (h : (wordNow g i w).use ≠ u) (hr : txtRows g = []) :
    wordNow ((txtE i u a b).run g) i w = wordNow g i w := by
  rw [txt_seq g i u a b w hr]; exact TextChange.change_other_use u a b _ h

/-- a text change creates no object and no event (it is a layer-3 effect, not a game action) -/
theorem txt_objs (i u a b) (g : Game) : ((txtE i u a b).run g).objs = g.objs ∧ ((txtE i u a b).run g).evs = g.evs := ⟨rfl, rfl⟩

end CR.TransformLoop
