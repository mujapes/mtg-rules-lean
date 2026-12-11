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

/-- 613.1d: a type-changing effect on object `id`: `set` replaces all types (205.1a), otherwise adds -/
structure TEff where
  id : Nat
  set : Bool
  v : TyV
  drop : Nat → Bool := fun _ => false   -- subtypes removed first ("loses all other creature types")

/-- 205.1a (R20): the instant and sorcery card-type bits, which a "becomes [type]" effect keeps -/
def isMask : Nat := 2 ^ SB.CT.instant ||| 2 ^ SB.CT.sorcery

def applyT (e : TEff) (cur : TyV) : TyV :=
  if e.set then { e.v with ctype := e.v.ctype ||| (cur.ctype &&& isMask) } else ⟨cur.ctype ||| e.v.ctype, cur.cre || e.v.cre, cur.subs.filter (fun x => !e.drop x) ++ e.v.subs⟩

/-- printed types (Perm.tyP, else by name), 702.151b reconfigure, plus 702.122a crew's "becomes a creature until end of turn" (Flag.eotCre, set
by EffI.animate and cleared at cleanup) so layer 4 never undoes a crew -/
def start (base : Nat → TyV) (o : GO) : TyV :=
  let b : TyV := match o.p.tyP with
    | some t => ⟨t.1, t.2.1, t.2.2⟩      -- 111.4: a token's types come from the effect that made it
    | none => base o.p.name
  -- 702.151b: an attached reconfigure permanent isn't a creature
  let cre := b.cre && !(o.p.reconf && o.p.attached.isSome)
  ⟨b.ctype, cre || o.p.kw.testBit Flag.eotCre, b.subs⟩

/-- printed types by card name, then the effects (list order = timestamp order, 613.7) -/
def tyD (base : Nat → TyV) (ds : List TEff) : Game → GO → TyV := fun _ o =>
  ds.foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) (start base o)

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

def teOf (t : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) : TEff := ⟨t.1, t.2.1, ⟨t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩, t.2.2.2.2.2.2⟩

/-- R43 (GAPS 338 (3), 702.161a): the turn-conditioned type effects in force: those of the active player (Game.apl) -/
def apTE (g : Game) : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) :=
  (g.teffAP.filter (fun e => e.1 = g.apl)).map (·.2)

/-- R48 (702.176a): o's impending cost was paid (Game.ext 20 = GameSpell.impPaidTag holds a row [id], written on entry) -/
def impPaid (g : Game) (o : GO) : Bool := (g.ext 20).any (fun r => r == [(o.p.id : Int)])

/-- R48 (702.176a third ability, 613.7a): "as long as its impending cost was paid and it has a time
counter (kind 4) on it, it's not a creature": a static ability of the permanent itself, so its timestamp
is the object's (older than every effect that names the new object): a layer-4 entry placed FIRST that
keeps the printed types and removes creature -/
def impE (base : Nat → TyV) (g : Game) (o : GO) : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) :=
  if impPaid g o && decide (0 < o.p.ctrs.count 4) then [(o.p.id, true, (start base o).ctype, false, (start base o).subs, false, fun _ => false)] else []

@[simp] theorem impE_default (base) (g : Game) (o : GO) (h : g.ext 20 = []) : impE base g o = [] := by
  simp [impE, impPaid, h]

/-- the PRE-STORE layer-4 fold of one object (printed types, impending, the active player's turn-conditioned
effects first, then Game.teffs in list order); the store pass below starts from it -/
def tyOld (base : Nat → TyV) : Game → GO → TyV := fun g o => tyD base ((impE base g o ++ apTE g ++ g.teffs).map teOf) g o

theorem tyOld_default (base) (g : Game) (o : GO) (h : g.teffAP = []) (hx : g.ext 20 = []) : tyOld base g o = tyD base (g.teffs.map teOf) g o := by
  simp [tyOld, apTE, h, hx]

/-! ## THE LAYER-4 STORE (rank-4 rows of tag 69) read through the general pass with 613.3 and 613.8
Row `[source, 4, mode, card-type bits, timestamp, end, cda, creature, target, need, new subtypes..., -1, dropped subtypes...]`:
mode 0 "becomes" (205.1a, sets all types), 1 "is also" (adds), 2 (305.7) sets land subtypes: drops the listed old
subtypes, adds the new ones, keeps card types and creature, and the land loses the abilities of its rules text.
target >= 0: that object; < 0: every battlefield object having all `need` card-type bits (what it applies to is read
on the current characteristics). cda != 0: from a characteristic-defining ability. end as in Game.lsLive. -/
structure TRow where
  src : Nat
  md : Nat
  ct : Nat
  ts : Nat
  cda : Bool
  cre : Bool
  tgt : Int
  need : Nat
  subs : List Nat
  drop : List Nat

def parseT (g : Game) : List Int → Option TRow
  | src :: rk :: md :: ct :: ts :: st :: cda :: cre :: tgt :: need :: ss =>
    if rk == 4 && lsLive g st then
      some ⟨src.toNat, md.toNat, ct.toNat, ts.toNat, cda != 0, cre != 0, tgt, need.toNat,
        (ss.takeWhile (0 ≤ ·)).map Int.toNat, ((ss.dropWhile (0 ≤ ·)).drop 1).map Int.toNat⟩
    else none
  | _ => none

/-- the live layer-4 rows of the store -/
def rowsT (g : Game) : List TRow := (g.ext lsTag).filterMap (parseT g)

/-- what layer 4 works on, per object id: its types, whether it is on the battlefield, whether the
abilities of its rules text are gone (305.7) -/
structure TS where
  ty : TyV
  bf : Bool
  lost : Bool

abbrev TM := Nat → TS

/-- 604.2/604.3: the row's effect exists: its source still has the ability (305.7 removes it) and, unless
it is a characteristic-defining ability (which functions in every zone), the source is on the battlefield -/
def TRow.alive (r : TRow) (m : TM) : Bool := !(m r.src).lost && (r.cda || (m r.src).bf)

/-- what the row applies to, read on the current characteristics -/
def TRow.hits (r : TRow) (m : TM) (i : Nat) : Bool :=
  if 0 ≤ r.tgt then i == r.tgt.toNat else (m i).bf && (((m i).ty.ctype &&& r.need) == r.need)

def TRow.ap (r : TRow) (s : TS) : TS :=
  if r.md == 0 then { s with ty := applyT { id := 0, set := true, v := ⟨r.ct, r.cre, r.subs⟩ } s.ty }
  else if r.md == 1 then { s with ty := applyT { id := 0, set := false, v := ⟨r.ct, r.cre, r.subs⟩ } s.ty }
  else { ty := { s.ty with subs := s.ty.subs.filter (fun x => !r.drop.contains x) ++ r.subs }, bf := s.bf, lost := true }

def TRow.f (r : TRow) (m : TM) : TM := fun i => if r.alive m && r.hits m i then r.ap (m i) else m i

def TRow.ce (r : TRow) : CEff TM := ⟨.type, r.ts, 0, 0, r.f⟩

/-- 613.8a(b) on the store: e depends on o when applying o changes e's existence or what it applies to
(over the game's objects) -/
def depT (ids : List Nat) (rs : List TRow) (m : TM) (e o : CEff TM) : Bool :=
  match rs.find? (·.ts == e.ts) with
  | some r => r.alive m != r.alive (o.f m) || ids.any (fun i => r.hits m i != r.hits (o.f m) i)
  | none => false

/-- 613.3: the effect comes from a characteristic-defining ability -/
def cdaT (rs : List TRow) (e : CEff TM) : Bool := rs.any (fun r => r.ts == e.ts && r.cda)

/-- 613.2 + 707.2: the layer-4 start reads the printed-type keys (token-defining types tyP, card name) of the
object's COPIABLE layer-1 value (l1k: copy effects and face-down applied, no layer-4/7 results); everything
else (id, counters, crewed/reconfigure status) from its own record -/
def keyT (g : Game) (x : GO) : GO := { x with p := { x.p with tyP := (l1k g x).tyP, name := (l1k g x).name } }

theorem keyT_plain (g : Game) (x : GO) (h : l1Hit g x.p.id = false) : keyT g x = x := by
  unfold keyT; rw [l1k_plain g x h]; rfl

/-- the pass starts from every object's pre-store layer-4 value (o itself for its own id), from layer 1 -/
def baseM (base : Nat → TyV) (g : Game) (o : GO) : TM := fun i =>
  if i == o.p.id then ⟨tyOld base g (keyT g o), o.zone == .battlefield, false⟩ else
  match g.objs.find? (·.p.id == i) with
  | some x => ⟨tyOld base g (keyT g x), x.zone == .battlefield, false⟩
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

theorem baseM_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) :
    baseM base (lay typeOf ty pt g) (layo typeOf ty pt g o) = baseM base g o := by
  funext i; unfold baseM
  rw [layo_id, tyOld_keyT_lay, layo_zone, lay_objs, List.find?_map]
  have hp : ((fun y : GO => y.p.id == i) ∘ layo typeOf ty pt g) = (fun y : GO => y.p.id == i) := by
    funext y; simp [layo_id]
  rw [hp]; split
  · rfl
  · cases g.objs.find? (fun y => y.p.id == i) with
    | none => rfl
    | some x => simp only [Option.map_some]; rw [tyOld_keyT_lay, layo_zone]

end CR.Gm

namespace CR.UNow
open CR CR.Gm CR.SB CR.LayerMap

/-- one object's characteristics on the pass -/
structure CV where
  ctrl : Nat
  txt : List (Nat × Nat × Nat)
  ty : TyV
  bf : Bool
  lost : Bool
  col : Nat
  kw : Nat
  kwp : List (Nat × Nat)
  abP : Option Nat
  abG : List (Nat × Nat)
  abX : List (Nat × Nat)

def cv0 : CV := ⟨0, [], ⟨0, false, []⟩, false, false, 0, 0, [], none, [], []⟩

/-- the layer-4 part of a value (what the type rows read and write) -/
def CV.tv (v : CV) : TS := ⟨v.ty, v.bf, v.lost⟩
def tsV (m : M CV) : TM := fun i => (m i).tv

/-- ONE row type for every store rank: layer, fixed target (≥ 0) or selector `need` read on the current value,
timestamp, CDA flag, 613.7n `res`, existence read on the current map (604.2/604.3/305.7), the change -/
structure URow where
  layer : Layer
  tgt : Int
  ts : Nat
  cda : Bool
  res : Bool
  alive : M CV → Bool
  need : CV → Bool
  f : CV → CV

def URow.hits (r : URow) (m : M CV) (i : Nat) : Bool := if 0 ≤ r.tgt then i == r.tgt.toNat else r.need (m i)
def URow.g (r : URow) (m : M CV) : M CV := fun j => if r.alive m && r.hits m j then r.f (m j) else m j
/-- a store row as an effect of the pass: 613.7n key `ap` 0 (static) / 2 (resolution); even keys mark effects that
are not the read object's own (see `mark`) -/
def URow.ce (k : Nat) (r : URow) : CEff (M CV) := ⟨r.layer, r.ts, if r.res then 2 else 0, rowKey + k, r.g⟩

def uRowOf (rs : List URow) (e : CEff (M CV)) : Option URow := if rowKey ≤ e.pos then rs[e.pos - rowKey]? else none

/-- 613.8a(b): e depends on o when applying o changes e's existence or what e applies to -/
def depU (ids : List Nat) (rs : List URow) (m : M CV) (e o : CEff (M CV)) : Bool :=
  match uRowOf rs e with
  | some r => r.alive m != r.alive (o.f m) || ids.any fun i => r.hits m i != r.hits (o.f m) i
  | none => false

def cdaU (rs : List URow) (e : CEff (M CV)) : Bool := (uRowOf rs e).any (·.cda)

def uCes (rs : List URow) : List (CEff (M CV)) := rs.zipIdx.map fun p => URow.ce p.2 p.1

/-- 613.1: the effect list layer by layer, each layer in 613.7 order -/
def uEs (own : List (CEff (M CV))) (rs : List URow) : List (CEff (M CV)) :=
  (List.range' 1 10).flatMap fun r => order ((own ++ uCes rs).filter (·.layer.rank == r))

def uPass (ids : List Nat) (base : M CV) (own : List (CEff (M CV))) (rs : List URow) : M CV :=
  LayerPass.charPass (depU ids rs) (cdaU rs) base (uEs own rs)

/-! ## The store rows -/

/-- 611.3c selector tail `tb :: cn :: _` read on the CURRENT value: on the battlefield, every card-type bit of
tb (layer 4 result of this pass), controlled by cn (cn ≥ 0; layer 2 result of this pass). No tail: on the
battlefield -/
def selU : List Int → CV → Bool
  | tb :: cn :: _, v => v.bf && (v.ty.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || v.ctrl == cn.toNat)
  | _, v => v.bf

/-- 604.2/604.3/305.7 on the current map: the source still has its rules-text abilities and is on the
battlefield, or the row is from a characteristic-defining ability -/
def srcLive (cda : Bool) (src : Nat) (m : M CV) : Bool := !(m src).lost && (cda || (m src).bf)

/-- rank 4 (layer 4): the TRow read by `parseT`, on the type view -/
def uTr (t : TRow) : URow :=
  ⟨.type, t.tgt, t.ts, t.cda, false, fun m => t.alive (tsV m), fun c => c.bf && (c.ty.ctype &&& t.need) == t.need,
   fun c => let s := t.ap c.tv; { c with ty := s.ty, lost := s.lost, abP := if s.lost then none else c.abP }⟩

/-- rank 2 (layer 2) `[obj, 2, md, pl, ts, end, cda, src, need, tail...]` -/
def uC (g : Game) : List Int → Option URow
  | obj :: r :: _md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == 2 && lsLive g st then
      some ⟨.control, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat,
        fun c => selU rest c && (decide (need < 0) || c.ctrl == need.toNat),
        fun c => if ctlIn g v.toNat then { c with ctrl := v.toNat } else c⟩
    else none
  | _ => none

/-- rank 3 (layer 3) `[obj, 3, use, a, b, ts, end, cda, src, tail...]`: word a used as `use` becomes b -/
def uX (g : Game) : List Int → Option URow
  | obj :: r :: u :: a :: b :: ts :: st :: cda :: src :: rest =>
    if r == 3 && lsLive g st then
      some ⟨.text, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat, selU rest,
        fun c => { c with txt := c.txt ++ [(u.toNat, a.toNat, b.toNat)] }⟩
    else none
  | _ => none

/-- ranks 5 / 6 (bits of one field): `[obj, rk, md, v, ts, end]` or `[obj, rk, md, v, ts, end, cda, src, need, tail...]` -/
def uN (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) : List Int → Option URow
  | [obj, r, md, v, ts, st] =>
    if r == rk && lsLive g st then some ⟨L, obj, ts.toNat, false, true, fun _ => true, fun _ => true,
      fun c => put c (lsBits md v.toNat (get c))⟩ else none
  | obj :: r :: md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == rk && lsLive g st then
      some ⟨L, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat,
        fun c => selU rest c && (get c &&& need.toNat) == need.toNat, fun c => put c (lsBits md v.toNat (get c))⟩
    else none
  | _ => none

/-- rank 12 (layer 6, keyword parameters) `[obj, 12, md, k, p, ts, end, cda, src, tail...]` -/
def uP (g : Game) : List Int → Option URow
  | obj :: r :: md :: k :: p :: ts :: st :: cda :: src :: rest =>
    if r == 12 && lsLive g st then
      some ⟨.ability, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat, selU rest,
        fun c => { c with kwp := if md == 2 then c.kwp.filter (·.1 != k.toNat) else c.kwp ++ [(k.toNat, p.toNat)] }⟩
    else none
  | _ => none

/-- the ability-instance change of a rank-13 row: 0 gains instance (nm, k), 1 loses all, 2 loses (nm, k) -/
def abF (md nm k : Nat) (c : CV) : CV :=
  match md with
  | 0 => { c with abG := c.abG ++ [(nm, k)] }
  | 1 => { c with abP := none, abG := [] }
  | _ => { c with abX := c.abX ++ [(nm, k)], abG := c.abG.filter (· != (nm, k)) }

/-- rank 13 (layer 6, abilities) `[obj, 13, md, nm, ts, end, k, ...]` -/
def uA (g : Game) : List Int → Option URow
  | obj :: r :: md :: nm :: ts :: st :: k :: _ =>
    if r == abRk && lsLive g st then
      some ⟨.ability, obj, ts.toNat, false, false, fun _ => true, fun _ => false, abF md.toNat nm.toNat k.toNat⟩
    else none
  | _ => none

/-- every live store row, type rows first -/
def uRows (g : Game) : List URow :=
  (rowsT g).map uTr ++ ((g.ext lsTag).filterMap (uC g) ++ (g.ext lsTag).filterMap (uX g) ++
    (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ++
    (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ++
    (g.ext lsTag).filterMap (uP g) ++ (g.ext lsTag).filterMap (uA g))

/-! ## Own effects and the start -/

/-- an effect on one field, put in its layer -/
def onF {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (e : CEff β) : CEff CV :=
  ⟨L, e.ts, e.ap, min e.pos (rowKey - 1), fun c => put c (e.f (get c))⟩

/-- o's own effects: control records, text changes, colour effects, designation grants and keyword effects
(each keyword effect carries its "for as long as" test, 611.2b) -/
def uOwnOf (g : Game) (x : GO) : List (CEff CV) :=
  (ctlEffs g x).map (onF .control (·.ctrl) fun c v => { c with ctrl := v }) ++
  (g.txt.filter (·.1 == x.p.id)).map (fun e => ⟨.text, 0, 0, 0, fun c => { c with txt := c.txt ++ [e.2] }⟩) ++
  (colEffs g x.p).map (onF .color (·.col) fun c v => { c with col := v }) ++
  (desEff x ++ kwEffsOf g x).map (onF .ability (·.kw) fun c v => { c with kw := v }) ++
  (kwPEffsOf g x).map (onF .ability (·.kwp) fun c v => { c with kwp := v })

/-- 613.7 keys of an own effect on the pass: `ap` doubled, odd exactly for the READ object's own effects (so a reader
can pick its own effects out of the shared pass; the order of keys is unchanged) -/
def mark (b : Bool) (e : CEff (M CV)) : CEff (M CV) := ⟨e.layer, e.ts, 2 * e.ap + (if b then 1 else 0), e.pos, e.f⟩

def uOwn (g : Game) (o : GO) : List (CEff (M CV)) :=
  (uOwnOf g o).map (fun e => mark true (lift o.p.id e)) ++
    (g.objs.filter (·.p.id != o.p.id)).flatMap fun x => (uOwnOf g x).map (fun e => mark false (lift x.p.id e))

/-- layer 1 (copy, face-down) of one object as the pass's start -/
def cvOf (tb : Nat → TyV) (g : Game) (x : GO) : CV :=
  ⟨ctlBase g x, [], tyOld tb g (keyT g x), x.zone == .battlefield, false, (l1 g x.p).color, (l1 g x.p).kw,
   kwpBase g x, if downNow g x.p.id then none else some (l1 g x.p).name, [], []⟩

def uBase (tb : Nat → TyV) (g : Game) (o : GO) : M CV := fun j =>
  if j == o.p.id then cvOf tb g o else
  match g.objs.find? (·.p.id == j) with
  | some x => cvOf tb g x
  | none => cv0

/-- THE ONE PASS -/
def uNow (tb : Nat → TyV) (g : Game) (o : GO) : M CV := uPass (objIds g) (uBase tb g o) (uOwn g o) (uRows g)

/-! ## Readers = projections -/
def tyU (tb : Nat → TyV) (g : Game) (o : GO) : TyV := (uNow tb g o o.p.id).ty
def ctlU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).ctrl
def colU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).col
def kwU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).kw
def kwpU (tb : Nat → TyV) (g : Game) (o : GO) : List (Nat × Nat) := (uNow tb g o o.p.id).kwp

/-- 612/613.1c: a word (use code, value) after the object's text substitutions, in the pass's order -/
def wordOf (v : CV) (u w : Nat) : Nat := v.txt.foldl (fun w s => if s.1 == u && s.2.1 == w then s.2.2 else w) w

/-- 113/613.1f: the ability instances of a value: the printed abilities of its layer-1 name (unless lost or
removed), then the granted instances; each with the text substitutions that apply to it (layer 3 feeds the
lookup: an ability reads its words through `wordOf`) -/
def abOf {β : Type} (tab : Nat → List β) (v : CV) : List (Nat × Nat × β) :=
  ((match v.abP with
    | some nm => (tab nm).zipIdx.map fun (x : β × Nat) => (nm, x.2, x.1)
    | none => []).filter fun (x : Nat × Nat × β) => !v.abX.contains (x.1, x.2.1)) ++
  v.abG.filterMap fun e => ((tab e.1)[e.2]?).map fun a => (e.1, e.2, a)

def abU {β : Type} (tab : Nat → List β) (tb : Nat → TyV) (g : Game) (o : GO) : List β :=
  (abOf tab (uNow tb g o o.p.id)).map (·.2.2)


/-! ## Structure of the effect list -/

theorem mem_uCes (rs : List URow) (e : CEff (M CV)) (h : e ∈ uCes rs) : ∃ k r, rs[k]? = some r ∧ e = URow.ce k r := by
  unfold uCes at h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.1 hp, rfl⟩

theorem uRowOf_ce (rs : List URow) (k : Nat) (r : URow) (h : rs[k]? = some r) : uRowOf rs (URow.ce k r) = some r := by
  simp [uRowOf, URow.ce, h]

theorem filter_flatMap_range (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∈ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = order ((own ++ uCes rs).filter (·.layer.rank == r)) := by
  unfold uEs; rw [List.filter_flatMap]
  have key : ∀ q, (order ((own ++ uCes rs).filter (·.layer.rank == q))).filter (·.layer.rank == r) =
      if q = r then order ((own ++ uCes rs).filter (·.layer.rank == r)) else [] := by
    intro q; split
    · subst q; apply List.filter_eq_self.2; intro e he
      have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2; exact this
    · rename_i hq; apply List.filter_eq_nil_iff.2; intro e he
      have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2
      simp at this ⊢; omega
  simp only [key]
  have hn : (List.range' 1 10).Nodup := List.nodup_range' ..
  generalize List.range' 1 10 = l at hr hn
  induction l with
  | nil => simp at hr
  | cons a t ih =>
    rw [List.flatMap_cons]; rw [List.nodup_cons] at hn
    by_cases ha : a = r
    · subst ha; simp only [ite_true]
      have : t.flatMap (fun q => if q = a then order ((own ++ uCes rs).filter (·.layer.rank == a)) else []) = [] := by
        apply List.flatMap_eq_nil_iff.2; intro q hq; have : q ≠ a := fun h => hn.1 (h ▸ hq); simp [this]
      rw [this, List.append_nil]
    · simp only [ha, ite_false, List.nil_append]
      exact ih (List.mem_of_ne_of_mem (fun h => ha h.symm) hr) hn.2

theorem filter_out_range (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∉ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = [] := by
  apply List.filter_eq_nil_iff.2; intro e he
  unfold uEs at he; obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 he
  have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2
  have hb := LayerPass.rank_range e.layer
  simp at this hr ⊢; intro h; rw [h] at hb; omega

/-! ## What touches the layer-4 view -/

/-- a row of the store other than a type row is not in layer 4 and keeps the type view -/
def KeepsTv (r : URow) : Prop := r.layer.rank ≠ 4 ∧ ∀ c, (r.f c).tv = c.tv

theorem uC_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; refine ⟨by simp [Layer.rank], fun c => ?_⟩; simp only; split <;> rfl
    · cases h
  · cases h

theorem uX_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uX g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uX at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => rfl⟩
    · cases h
  · cases h

theorem uN_keeps (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (hL : L.rank ≠ 4)
    (hp : ∀ c v, (put c v).tv = c.tv) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uN g rk L get put)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uN at h; split at h
  · split at h
    · cases h; exact ⟨hL, fun c => hp _ _⟩
    · cases h
  · split at h
    · cases h; exact ⟨hL, fun c => hp _ _⟩
    · cases h
  · cases h

theorem uP_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uP g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uP at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => rfl⟩
    · cases h
  · cases h

theorem abF_tv (md nm k : Nat) (c : CV) : (abF md nm k c).tv = c.tv := by
  unfold abF; split <;> rfl

theorem uA_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uA g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uA at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => abF_tv _ _ _ c⟩
    · cases h
  · cases h

/-- every non-type row of the store keeps the type view -/
theorem rest_keeps (g : Game) (r : URow)
    (h : r ∈ (g.ext lsTag).filterMap (uC g) ++ (g.ext lsTag).filterMap (uX g) ++
    (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ++
    (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ++
    (g.ext lsTag).filterMap (uP g) ++ (g.ext lsTag).filterMap (uA g)) : KeepsTv r := by
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact uC_keeps g r h
  · exact uX_keeps g r h
  · exact uN_keeps g 5 .color (·.col) (fun c v => { c with col := v }) (by simp [Layer.rank]) (fun _ _ => rfl) r h
  · exact uN_keeps g 6 .ability (·.kw) (fun c v => { c with kw := v }) (by simp [Layer.rank]) (fun _ _ => rfl) r h
  · exact uP_keeps g r h
  · exact uA_keeps g r h

theorem onF_tv {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (hp : ∀ c v, (put c v).tv = c.tv)
    (e : CEff β) (c : CV) : ((onF L get put e).f c).tv = c.tv := hp _ _

/-- every own effect is outside layer 4 and keeps the type view -/
theorem own_keeps (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) : e.layer.rank ≠ 4 ∧ ∀ c, (e.f c).tv = c.tv := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  all_goals exact ⟨by simp [Layer.rank, onF], fun c => rfl⟩

theorem uOwn_keeps (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    e.layer.rank ≠ 4 ∧ ∀ m, tsV (e.f m) = tsV m := by
  have lk : ∀ (b : Bool) (i : Nat) (e0 : CEff CV), (e0.layer.rank ≠ 4 ∧ ∀ c, (e0.f c).tv = c.tv) →
      (mark b (lift i e0)).layer.rank ≠ 4 ∧ ∀ m, tsV ((mark b (lift i e0)).f m) = tsV m := by
    intro b i e0 ⟨h1, h2⟩; refine ⟨h1, fun m => ?_⟩; funext j; simp only [tsV, lift, mark]; split
    · exact h2 _
    · rfl
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact lk _ _ _ (own_keeps g o e0 h0)
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact lk _ _ _ (own_keeps g x e0 h0)

/-- a type row on the type view IS the TRow effect (`TRow.f`) -/
theorem tsV_uTr (t : TRow) (m : M CV) : tsV ((uTr t).g m) = t.f (tsV m) := by
  funext j
  have hv : ∀ s : TS, (⟨(t.ap s).ty, s.bf, (t.ap s).lost⟩ : TS) = t.ap s := by
    intro s; unfold TRow.ap; split
    · rfl
    · split <;> rfl
  have hh : (uTr t).hits m j = t.hits (tsV m) j := by
    simp only [URow.hits, TRow.hits, uTr, tsV, CV.tv]; rfl
  have key : ∀ b : Bool, CV.tv (if b = true then (uTr t).f (m j) else m j) = if b = true then t.ap (m j).tv else (m j).tv := by
    intro b; cases b
    · rfl
    · exact hv _
  show CV.tv (if ((uTr t).alive m && (uTr t).hits m j) = true then (uTr t).f (m j) else m j) = TRow.f t (tsV m) j
  rw [key]; simp only [hh, TRow.f]; rfl


theorem mem_uEs (own : List (CEff (M CV))) (rs : List URow) (e : CEff (M CV)) (h : e ∈ uEs own rs) : e ∈ own ++ uCes rs := by
  unfold uEs at h; obtain ⟨q, _, he⟩ := List.mem_flatMap.1 h
  exact (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1

theorem g_keeps (r : URow) (h : ∀ c, (r.f c).tv = c.tv) (m : M CV) : tsV (r.g m) = tsV m := by
  funext j; simp only [tsV, URow.g]; split
  · exact h _
  · rfl

theorem uRows_get (g : Game) (k : Nat) (r : URow) (h : (uRows g)[k]? = some r) :
    (∃ t ∈ rowsT g, r = uTr t) ∨ KeepsTv r := by
  have hm := List.mem_of_getElem? h
  unfold uRows at hm; rcases List.mem_append.1 hm with h1 | h1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1; exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr (rest_keeps g r h1)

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
theorem tyU_old (tb : Nat → TyV) (g : Game) (o : GO) (h : rowsT g = []) : tyU tb g o = tyOld tb g (keyT g o) := by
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

/-- THEOREM (WG.tyS for the one pass): recomputing layers 4 + 7 into the records (the window step `lay`, with
ANY type and P/T rule) never changes the type view of the one pass -/
theorem tsV_lay (typeOf ty) (pt : Game → GO → Nat × Int) (tb : Nat → TyV) (g : Game) (o : GO) :
    tsV (uNow tb (lay typeOf ty pt g) (layo typeOf ty pt g o)) = tsV (uNow tb g o) := by
  have hT : rowsT (lay typeOf ty pt g) = rowsT g := rfl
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
      · intro x y hxy e o he ho; exact dep4 (lay typeOf ty pt g) g hT.symm (objIds_lay typeOf ty pt g).symm x y hxy e o he ho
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
theorem tyG_old (base) (g : Game) (o : GO) (h : rowsT g = []) : tyG base g o = tyOld base g (keyT g o) :=
  UNow.tyU_old base g o h

/-- BRIDGE: no layer-4 rows and o is not a copy / not face down: the old reader -/
theorem tyG_old_plain (base) (g : Game) (o : GO) (h : rowsT g = []) (hl : l1Hit g o.p.id = false) : tyG base g o = tyOld base g o := by
  rw [tyG_old base g o h, keyT_plain g o hl]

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
/-- an effect that makes object i gain/become types from now on (611.2 lasting effect) -/
theorem keyT_id (g : Game) (x : GO) : (keyT g x).p.id = x.p.id := rfl
theorem l1_teffs (g : Game) (t) (s : Perm) : l1 { g with teffs := t } s = l1 g s := by
  unfold l1 l1Hit cpNow; rw [lsAllK_congr g { g with teffs := t } rfl rfl rfl rfl rfl]; rfl
theorem impE_keyT_nil (base) (g : Game) (o : GO) (h : impE base g o = []) : impE base g (keyT g o) = [] := by
  revert h; unfold impE impPaid; simp only [keyT]; split <;> simp_all

theorem keyT_teffs (g : Game) (t) (x : GO) : keyT { g with teffs := t } x = keyT g x := by
  unfold keyT l1k; rw [show erG { g with teffs := t } = { erG g with teffs := t } from rfl, l1_teffs]

def addTE (t : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) (g : Game) : Game := { g with teffs := g.teffs ++ [t] }

theorem μ_addTE (t) (g : Game) : μ (addTE t g) = μ g := rfl

/-- 205.1a: a newly created "becomes a [type]" effect decides the object's types -/
theorem addTE_set (base) (g : Game) (o : GO) (c : Nat) (cr : Bool) (sb : List Nat) (e : Bool) (hr : rowsT g = []) :
    tyG base (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) o = ⟨c ||| ((tyG base g o).ctype &&& isMask), cr, sb⟩ := by
  have ea : apTE (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) = apTE g := rfl
  have ei : ∀ x, impE base (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) x = impE base g x := fun _ => rfl
  rw [tyG_old base (addTE _ g) o hr, tyG_old base g o hr, show keyT (addTE (o.p.id, true, c, cr, sb, e, fun _ => false) g) o = keyT g o from keyT_teffs g _ o]; simp only [tyOld, ea, ei, keyT_id]; simp only [addTE, ← List.append_assoc]; simp [tyD, List.foldl_append, teOf, applyT, keyT_id]

/-- THEOREM (613.7 timestamps, GAPS 298): crew after a "becomes [types]" effect still makes the
Vehicle a creature (EffI.animate appends its own layer-4 entry) -/
theorem crew_after_set (base) (g : Game) (o : GO) (pre : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool))) (hr : rowsT g = []) :
    (tyG base { g with teffs := pre ++ [(o.p.id, false, 0, true, [], true, fun _ => false)] } o).cre = true := by
  rw [tyG_old base { g with teffs := pre ++ [(o.p.id, false, 0, true, [], true, fun _ => false)] } o hr, keyT_teffs]; simp only [tyOld, keyT_id, ← List.append_assoc]; simp [tyD, List.foldl_append, teOf, applyT, keyT_id]

end CR.Gm
