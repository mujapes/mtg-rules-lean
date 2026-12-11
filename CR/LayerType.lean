import CR.GameWin
import CR.SubtypeType
import CR.GameStatic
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

/-- 613.1d layer 4 as the loop reads it (WG.ty = tyG base) -/
def tyG (base : Nat → TyV) : Game → GO → TyV := fun g o => (passT base g o o.p.id).ty

theorem stepL_nil {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (c : χ) (r : Nat) : LayerPass.stepL dep isCDA [] c r = c := by
  simp [LayerPass.stepL, LayerPass.grp, sched]

theorem charPass_nil {χ : Type} (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (c : χ) : LayerPass.charPass dep isCDA c [] = c := by
  unfold LayerPass.charPass; rw [show LayerPass.stepL dep isCDA ([] : List (CEff χ)) = fun c _ => c from funext fun c => funext fun r => stepL_nil dep isCDA c r]
  generalize List.range' 1 10 = l; induction l generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih c

/-- BRIDGE: tyG is the general pass over the store -/
theorem tyG_eq (base) (g : Game) (o : GO) : tyG base g o = (passT base g o o.p.id).ty := rfl

/-- BRIDGE: with no layer-4 rows in the store, tyG is the old reader -/
theorem tyG_old (base) (g : Game) (o : GO) (h : rowsT g = []) : tyG base g o = tyOld base g (keyT g o) := by
  simp [tyG, passT, h, charPass_nil, baseM]

/-- BRIDGE: no layer-4 rows and o is not a copy / not face down: the old reader -/
theorem tyG_old_plain (base) (g : Game) (o : GO) (h : rowsT g = []) (hl : l1Hit g o.p.id = false) : tyG base g o = tyOld base g o := by
  rw [tyG_old base g o h, keyT_plain g o hl]

theorem tyG_default (base) (g : Game) (o : GO) (h : g.teffAP = []) (hx : g.ext 20 = []) (hr : rowsT g = []) (hl : l1Hit g o.p.id = false) : tyG base g o = tyD base (g.teffs.map teOf) g o := by
  rw [tyG_old_plain base g o hr hl, tyOld_default base g o h hx]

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

/-- recomputing layers 4+7 with ANY layer-4 rule never changes what tyG reads -/
theorem tyG_lay (typeOf ty) (base) (pt : Game → GO → Nat × Int) (g : Game) (o : GO) :
    tyG base (lay typeOf ty pt g) (layo typeOf ty pt g o) = tyG base g o := by
  have hr : rowsT (lay typeOf ty pt g) = rowsT g := rfl
  have hi : (lay typeOf ty pt g).objs.map (·.p.id) = g.objs.map (·.p.id) := by
    simp [lay_objs, List.map_map, Function.comp_def, layo_id]
  simp only [tyG, passT, hr, hi, baseM_lay, layo_id]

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
