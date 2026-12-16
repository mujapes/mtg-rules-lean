import CR.KwTrigRes
import CR.CovW1c_K07
/-!
# W3 K21: triggered keywords as rows of the machine's keyword table (Game.kwT, W3 hub)

Each keyword below is ONE row `KT` (its flag, the zone it functions in, its trigger condition read
from the event and the game view) plus its effect, the rules' effect for the row's stack keys
(`Rules.eff` of an isKT key; the loop resolves such an entry exactly so, KwTrigRes.kt_resolves).
For every game whose table holds the row (at any index j) the theorems state:
* the trigger: an object on the battlefield, face up, with an instance (flag, N) of the keyword in
  its LIVE keyword list (kwP6) triggers on exactly the keyword's event, controlled by its controller,
  with N and the event's subject in the key (`*_fires`, `*_iff`); every instance separately
  (KwTrigGen.kt_each); the loop puts it on the waiting list (KwTrigRes.kt_trigC / kt_begT);
* the effect as the rule states it, on the machine's own operations (layer-7 store for "gets
  +a/+b until end of turn" with CovW1c_K07.modE_pt; counters, tokens, zone moves, designations).
Flags (parameterised keyword list): 200 chapter (hub, GameValidAllP1.kwChapter), 201.. below.
No card names; every theorem is quantified over all games, objects, instances and rows.
-/
namespace CR.CovW3_K21
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.LayerStore CR.PTDepend CR.PTLock CR.PTLayered CR.PTStatic

/-! ## flags -/
def fRampage : Nat := 201
def fFlanking : Nat := 203
def fFading : Nat := 205
def fStorm : Nat := CR.GameValidStack.stormFlag
def fModular : Nat := 208
def fBushido : Nat := 209
def fGraft : Nat := 211
def fRipple : Nat := 213
def fVanishing : Nat := 214
def fFrenzy : Nat := 215
def fGravestorm : Nat := CR.GameValidStack.gravestormFlag
def fPoisonous : Nat := 217
def fPersist : Nat := 220
def fExalted : Nat := 221
def fAnnihilator : Nat := 222
def fLivingWeapon : Nat := 224
def fUndying : Nat := 225
def fEvolve : Nat := 227
def fDethrone : Nat := 229
def fProwess : Nat := 230
def fRenown : Nat := 232
def fMelee : Nat := 234
def fFabricate : Nat := 235
def fAfterlife : Nat := 237
def fDecayed : Nat := 239
def fTraining : Nat := 240
def fJobSelect : Nat := 243

/-- the general firing statement for a row that functions on the battlefield -/
theorem fires_bf (t : KT) (hzt : t.zone = .battlefield) (g : Game) (j : Nat) (ht : g.kwT[j]? = some t)
    (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .battlefield) (hd : downNow g o.p.id = false)
    (p : Nat) (hp : (t.flag, p) ∈ kwP6 g o) (e : Event) (x : Nat) (hx : t.pat g.view o p e = some x)
    (within : triggerEventInRange g o e = true) :
    (⟨o.p.ctrl, (o.p.id, kwKey j p o.p.ctrl x)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e := by
  rw [← trigCtl_bf o hz]
  exact kt_fires_mem g e o ho hd (by simp [triggerFacePublic, hz, publicZ]) j t ht (hz.trans hzt.symm) p hp x hx within

/-! ## event patterns shared by several keywords -/

/-- "whenever this creature attacks" (508.3a: declared as an attacker) -/
def attackP (o : GO) : Event → Option Nat
  | .attacks a => if a == o.p.id then some a else none
  | _ => none

/-- "when this permanent is put into a graveyard from the battlefield" (looks back, 603.10a: o is the
permanent as it last existed); the subject is the card's new id in the graveyard (400.7) -/
def diesP (o : GO) : Event → Option Nat
  | .zone old new .battlefield .graveyard => if old == o.p.id then some new else none
  | _ => none

/-- "when this permanent enters" -/
def etbP (o : GO) : Event → Option Nat
  | .zone _ n _ .battlefield => if n == o.p.id then some n else none
  | _ => none

/-- "at the beginning of your upkeep" (603.2b: the upkeep begin event for o's controller's individual or shared turn) -/
def upkP (v : GV) (o : GO) : Event → Option Nat
  | .begin 1 ap => if v.onTurn ap o.p.ctrl then some o.p.id else none
  | _ => none

theorem attackP_iff (o : GO) (e : Event) (x : Nat) : attackP o e = some x ↔ e = .attacks o.p.id ∧ x = o.p.id := by
  unfold attackP; split
  · rename_i a
    constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨h, rfl⟩; simp at h; subst h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨rfl, rfl⟩; rename_i hh; exact absurd rfl (hh o.p.id)

theorem diesP_iff (o : GO) (e : Event) (x : Nat) : diesP o e = some x ↔ e = .zone o.p.id x .battlefield .graveyard := by
  unfold diesP; split
  · rename_i old new
    constructor
    · intro h; split at h <;> simp_all
    · intro h; simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  · constructor
    · intro h; cases h
    · intro h; subst h; rename_i hh; exact absurd rfl (hh o.p.id x)

/-- 700.4: a dies predicate matches exactly a move from the battlefield
to a graveyard. The old ID identifies the permanent that died. -/
theorem dies_event (o : GO) (event : Event) :
    (diesP o event).isSome = true ↔ ∃ new, event = .zone o.p.id new .battlefield .graveyard := by
  constructor
  · intro matched
    cases found : diesP o event with
    | none => simp [found] at matched
    | some new => exact ⟨new, (diesP_iff o event new).mp found⟩
  · rintro ⟨new, rfl⟩
    simp [diesP]

theorem etbP_iff (o : GO) (e : Event) (x : Nat) : etbP o e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := by
  unfold etbP; split
  · rename_i old n fr
    constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨a, b, h, rfl⟩; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨a, b, rfl, rfl⟩; rename_i hh; exact absurd rfl (hh a o.p.id b)

theorem upkP_iff (v : GV) (o : GO) (e : Event) (x : Nat) :
    upkP v o e = some x ↔ ∃ ap, e = .begin 1 ap ∧ v.onTurn ap o.p.ctrl = true ∧ x = o.p.id := by
  unfold upkP; split
  · rename_i ap
    constructor
    · intro h
      split at h
      · rename_i hturn
        exact ⟨ap, rfl, hturn, (Option.some.inj h).symm⟩
      · cases h
    · rintro ⟨seat, he, ht, rfl⟩
      cases he
      simp [ht]
  · rename_i hNoMatch
    constructor
    · intro h; cases h
    · rintro ⟨ap, rfl, _, _⟩
      exact absurd rfl (hNoMatch ap)

/-! ## "gets +a/+b until end of turn" through the layer-7 store -/

/-- THEOREM schema (613.4c, 611.2a/514.2): the pump of a keyword effect changes the target's layered
P/T by exactly a/b (any base, any other P/T effects, no switch) and moves no object -/
theorem pump_pt (base : Nat → Int × Int) (t : Nat) (a b : Game → Int) (g : Game) (o : GO) (hi : o.p.id = t)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((modE (fun _ => t) a b true).run g) o =
      ((ptI base (fun _ => []) g o).1 + a g, (ptI base (fun _ => []) g o).2 + b g) ∧
    ((modE (fun _ => t) a b true).run g).objs = g.objs :=
  CovW1c_K07.modE_pt base (fun _ => t) a b true g o hi hsw

/-! ## 702.83 exalted -/

def exaltedT : KT := { flag := fExalted, pat := fun _ o _ e => match e with
  | .attacksAlone a ap => if ap == o.p.ctrl then some a else none
  | _ => none }

/-- 702.83a: "that creature gets +1/+1 until end of turn" (the subject of the key) -/
def exaltedE (k : Nat × Nat) : EffI := modE (fun _ => ktX k) (fun _ => 1) (fun _ => 1) true

/-- THEOREM (702.83a, 702.83b, 506.5): an exalted instance on a permanent triggers exactly when a
creature its controller controls attacks alone (the attacksAlone event of the declaration: the only
creature declared as an attacker, 506.5), once per instance, referring to that creature -/
theorem exalted_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    exaltedT.pat v o p e = some x ↔ e = .attacksAlone x o.p.ctrl := by
  simp only [exaltedT]; split
  · rename_i a ap
    constructor
    · intro h; split at h <;> simp_all
    · intro h; simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  · constructor
    · intro h; cases h
    · intro h; subst h; rename_i hh; exact absurd rfl (hh x o.p.ctrl)

theorem exalted_fires (g : Game) (j : Nat) (ht : g.kwT[j]? = some exaltedT) (o : GO) (ho : o ∈ g.objs)
    (hz : o.zone = .battlefield) (hd : downNow g o.p.id = false) (p : Nat) (hp : (fExalted, p) ∈ kwP6 g o) (a : Nat) :
    (⟨o.p.ctrl, (o.p.id, kwKey j p o.p.ctrl a)⟩ : Waiting (Nat × Nat)) ∈ ktFires g (.attacksAlone a o.p.ctrl) :=
  fires_bf exaltedT rfl g j ht o ho hz hd p hp _ a ((exalted_iff _ o p _ a).mpr rfl) (by simp [triggerEventInRange, trigCtl, hz])

/-- THEOREM (702.83a): exalted's effect gives the creature that attacked alone +1/+1 (layer 7c, until end of turn) -/
theorem exalted_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = ktX k)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((exaltedE k).run g) o = ((ptI base (fun _ => []) g o).1 + 1, (ptI base (fun _ => []) g o).2 + 1) :=
  (pump_pt base (ktX k) _ _ g o hi hsw).1

/-! ## 702.45 bushido N -/

def bushidoT : KT := { flag := fBushido, pat := fun _ o _ e => match e with
  | .blocksAny b => if b == o.p.id then some b else none
  | .becomesBlocked a => if a == o.p.id then some a else none
  | _ => none }

/-- 702.45a: "it gets +N/+N until end of turn" (N = the instance's parameter, in the key) -/
def bushidoE (k : Nat × Nat) : EffI := modE (fun _ => k.1) (fun _ => (ktP k : Int)) (fun _ => (ktP k : Int)) true

/-- THEOREM (702.45a, 509.3a/c): a bushido N instance triggers exactly when its creature blocks or
becomes blocked (once per declaration), and its effect gives that creature +N/+N -/
theorem bushido_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    bushidoT.pat v o p e = some x ↔ (e = .blocksAny o.p.id ∨ e = .becomesBlocked o.p.id) ∧ x = o.p.id := by
  simp only [bushidoT]; split
  · rename_i b; constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨h, rfl⟩; rcases h with h | h <;> simp at h; subst h; simp
  · rename_i a; constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨h, rfl⟩; rcases h with h | h <;> simp at h; subst h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨h | h, rfl⟩ <;> subst h <;> simp_all

theorem bushido_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = k.1)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((bushidoE k).run g) o =
      ((ptI base (fun _ => []) g o).1 + ktP k, (ptI base (fun _ => []) g o).2 + ktP k) :=
  (pump_pt base k.1 _ _ g o hi hsw).1

/-! ## 702.68 frenzy N -/

def frenzyT : KT := { flag := fFrenzy, pat := fun _ o _ e => match e with
  | .unblocked a => if a == o.p.id then some a else none
  | _ => none }

def frenzyE (k : Nat × Nat) : EffI := modE (fun _ => k.1) (fun _ => (ktP k : Int)) (fun _ => 0) true

/-- THEOREM (702.68a, 509.3g): frenzy N triggers exactly when its creature attacks and isn't blocked
(the unblocked event of the blocker declaration), and gives it +N/+0 -/
theorem frenzy_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    frenzyT.pat v o p e = some x ↔ e = .unblocked o.p.id ∧ x = o.p.id := by
  simp only [frenzyT]; split
  · rename_i a; constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨h, rfl⟩; simp at h; subst h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨rfl, rfl⟩; rename_i hh; exact absurd rfl (hh o.p.id)

theorem frenzy_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = k.1)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((frenzyE k).run g) o =
      ((ptI base (fun _ => []) g o).1 + ktP k, (ptI base (fun _ => []) g o).2 + 0) :=
  (pump_pt base k.1 _ _ g o hi hsw).1

/-! ## 702.25 flanking -/

def flankingT : KT := { flag := fFlanking, pat := fun v o _ e => match e with
  | .blocks b a => if a == o.p.id && !((v.kw b).any (fun q => q.1 == fFlanking)) then some b else none
  | _ => none }

/-- "the blocking creature gets -1/ -1 until end of turn" -/
def flankingE (k : Nat × Nat) : EffI := modE (fun _ => ktX k) (fun _ => -1) (fun _ => -1) true

/-- THEOREM (702.25a, 509.3b): flanking triggers exactly when its creature becomes blocked by a
creature without flanking (live keywords of the blocker), once per such blocker, and that blocker
gets -1/ -1 -/
theorem flanking_iff (g : Game) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    flankingT.pat g.view o p e = some x ↔ e = .blocks x o.p.id ∧ ((g.view.kw x).any (fun q => q.1 == fFlanking)) = false := by
  simp only [flankingT]; split
  · rename_i b a; constructor
    · intro h; split at h
      · rename_i hc; simp at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact ⟨by rw [hc.1], hc.2⟩
      · cases h
    · rintro ⟨h, hf⟩; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [hf]
  · constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; subst h; rename_i hh; exact absurd rfl (hh x o.p.id)

theorem flanking_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = ktX k)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((flankingE k).run g) o =
      ((ptI base (fun _ => []) g o).1 + -1, (ptI base (fun _ => []) g o).2 + -1) :=
  (pump_pt base (ktX k) _ _ g o hi hsw).1

/-! ## guarded patterns -/

def guard (c : Nat → Bool) (h : Option Nat) : Option Nat := h.bind fun y => if c y then some y else none

theorem guard_iff (c : Nat → Bool) (h : Option Nat) (x : Nat) : guard c h = some x ↔ h = some x ∧ c x = true := by
  unfold guard; cases h with
  | none => simp
  | some y =>
    simp only [Option.bind_some]
    constructor
    · intro hh; split at hh
      · simp at hh; subst hh; simp_all
      · cases hh
    · rintro ⟨hy, hc⟩; simp at hy; subst hy; simp [hc]

/-- the events of the current combat: those after the last beginning of combat (step code 4,
logged by the W3 hub's begT) -/
def sinceCombat (l : List Event) : List Event :=
  l.foldl (fun acc e => match e with | .begin 4 _ => [] | _ => acc ++ [e]) []

/-- a bookkeeping effect that logs one event (an action keyword's "whenever ... [verb]s", 701/702) -/
def logE (e : Event) : EffI := .book (fun g => { g with evs := g.evs ++ [e] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-! ## 702.23 rampage N -/

def rampageT : KT := { flag := fRampage, pat := fun _ o _ e => match e with
  | .becomesBlocked a => if a == o.p.id then some a else none
  | _ => none }

/-- blockers of a this combat: block declarations naming a since the combat began -/
def blockersOf (g : Game) (a : Nat) : Nat :=
  ((sinceCombat g.evs).filter (fun e => match e with | .blocks _ a' => a' == a | _ => false)).length

/-- 702.23a/b: "+N/+N for each creature blocking it beyond the first", computed as it resolves -/
def rampageE (k : Nat × Nat) : EffI :=
  modE (fun _ => k.1) (fun g => (ktP k : Int) * ((blockersOf g k.1 : Int) - 1)) (fun g => (ktP k : Int) * ((blockersOf g k.1 : Int) - 1)) true

/-- THEOREM (702.23a): rampage N triggers exactly when its creature becomes blocked -/
theorem rampage_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    rampageT.pat v o p e = some x ↔ e = .becomesBlocked o.p.id ∧ x = o.p.id := by
  simp only [rampageT]; split
  · rename_i a; constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨h, rfl⟩; simp at h; subst h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨rfl, rfl⟩; rename_i hh; exact absurd rfl (hh o.p.id)

/-- THEOREM (702.23a, 702.23b): the bonus is N times the blockers beyond the first, counted once, on
the game as the ability resolves (the value is written into the layer-7 row then; later blocks do
not change it) -/
theorem rampage_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = k.1)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((rampageE k).run g) o =
      ((ptI base (fun _ => []) g o).1 + (ktP k : Int) * ((blockersOf g k.1 : Int) - 1),
       (ptI base (fun _ => []) g o).2 + (ktP k : Int) * ((blockersOf g k.1 : Int) - 1)) :=
  (pump_pt base k.1 _ _ g o hi hsw).1

/-! ## 702.70 poisonous N -/

def poisonousT : KT := { flag := fPoisonous, pat := fun _ o _ e => match e with
  | .dmgPl s pl _ cmb => if s == o.p.id && cmb then some pl else none
  | _ => none }

def poisonousE (k : Nat × Nat) : EffI := .prims k.1 [.poison (ktX k) (ktP k)]

/-- THEOREM (702.70a, 510.2): poisonous N triggers exactly when its creature deals combat damage to
a player, referring to that player; the effect gives that player N poison counters (a player still in the game) -/
theorem poisonous_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    poisonousT.pat v o p e = some x ↔ ∃ n, e = .dmgPl o.p.id x n true := by
  simp only [poisonousT]; split
  · rename_i s pl n cmb; constructor
    · intro h; split at h
      · rename_i hc; simp at h hc; subst h; obtain ⟨rfl, rfl⟩ := hc; exact ⟨n, rfl⟩
      · cases h
    · rintro ⟨m, hm⟩; simp at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm; simp
  · constructor
    · intro h; cases h
    · rintro ⟨m, rfl⟩; rename_i hh; exact absurd rfl (hh o.p.id x m true)

theorem poisonous_eff (k : Nat × Nat) (g : Game) (hl : liveP g (ktX k) = true) :
    ((poisonousE k).run g).pls = g.pls.modify (ktX k) (fun q => { q with poison := q.poison + ktP k }) := by
  by_cases hz : ktP k = 0
  · rw [hz, modify_poison_zero]; simp [poisonousE, EffI.run, runPrims, prim, hl, hz]
  · simp [poisonousE, EffI.run, runPrims, prim, hl, hz]

/-! ## 702.93 undying and 702.79 persist -/

def undyingT : KT := { flag := fUndying, pat := fun _ o _ e => if o.p.plus == 0 then diesP o e else none }
def persistT : KT := { flag := fPersist, pat := fun _ o _ e => if o.p.minus == 0 then diesP o e else none }

/-- "return it to the battlefield under its owner's control with a +1/+1 (-1/ -1) counter on it": the
card (subject of the key, its new id in the graveyard) moves to the battlefield; the counter goes on
the new object (bind: 400.7, the id the move gives) -/
def undyingE (k : Nat × Nat) : EffI := .bind (.move (ktX k) .battlefield) (fun n => .prims k.1 [.plus n 1])
def persistE (k : Nat × Nat) : EffI := .bind (.move (ktX k) .battlefield) (fun n => .prims k.1 [.minus n 1])

/-- THEOREM (702.93a, 603.10a, 603.4): undying triggers exactly when its permanent is put into a
graveyard from the battlefield having had no +1/+1 counters (read as it last existed: the event looks
back), referring to the card in the graveyard -/
theorem undying_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    undyingT.pat v o p e = some x ↔ o.p.plus = 0 ∧ e = .zone o.p.id x .battlefield .graveyard := by
  simp only [undyingT]; split
  · rename_i h; simp at h; rw [diesP_iff]; simp [h]
  · rename_i h; simp at h; simp [h]

theorem persist_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    persistT.pat v o p e = some x ↔ o.p.minus = 0 ∧ e = .zone o.p.id x .battlefield .graveyard := by
  simp only [persistT]; split
  · rename_i h; simp at h; rw [diesP_iff]; simp [h]
  · rename_i h; simp at h; simp [h]

/-- THEOREM (702.93a, 702.79a): the effect returns the card and puts the counter on the object it became -/
theorem undying_eff (k : Nat × Nat) (g : Game) :
    (undyingE k).run g = runPrims k.1 ((EffI.move (ktX k) .battlefield).run g) [.plus g.fresh 1] := rfl
theorem persist_eff (k : Nat × Nat) (g : Game) :
    (persistE k).run g = runPrims k.1 ((EffI.move (ktX k) .battlefield).run g) [.minus g.fresh 1] := rfl

/-! ## 702.135 afterlife N -/

def afterlifeT : KT := { flag := fAfterlife, pat := fun _ o _ e => diesP o e }

/-- the Spirit token: 1/1 white and black, flying (card data: name/subtype codes) -/
def spiritP (c : Nat) : SB.Perm :=
  { id := 0, ctrl := c, tough := 1, damage := 0, dt := false, legend := false, name := 0, power := 1,
    creatureOrBattle := true, kw := 2 ^ SB.Flag.flying, color := 2 ^ SB.Col.white ||| 2 ^ SB.Col.black }

def seqN : Nat → EffI → EffI
  | 0, _ => .prims 0 []
  | n + 1, e => .seq e (seqN n e)

def afterlifeE (k : Nat × Nat) : EffI := seqN (ktP k) (.under (.token (spiritP (ktC k))) (ktC k))

theorem afterlife_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    afterlifeT.pat v o p e = some x ↔ e = .zone o.p.id x .battlefield .graveyard := diesP_iff o e x

theorem under_token_len (p : SB.Perm) (c : Nat) (g : Game) (hl : liveP g c = true) :
    ((EffI.under (.token p) c).run g).objs.length = g.objs.length + 1 ∧ liveP ((EffI.under (.token p) c).run g) c = true := by
  simp only [EffI.run]
  rw [if_neg (by simp [hl])]
  refine ⟨by simp [onObj, create], ?_⟩
  simpa [liveP, onObj, create] using hl

/-- THEOREM (702.135a): afterlife N creates exactly N tokens (for a controller still in the game) -/
theorem afterlife_eff (k : Nat × Nat) (g : Game) (hl : liveP g (ktC k) = true) :
    ((afterlifeE k).run g).objs.length = g.objs.length + ktP k := by
  unfold afterlifeE
  generalize ktP k = n
  induction n generalizing g with
  | zero => simp [seqN, EffI.run, runPrims]
  | succ n ih =>
    have h := under_token_len (spiritP (ktC k)) (ktC k) g hl
    have e : (seqN (n+1) (.under (.token (spiritP (ktC k))) (ktC k))).run g =
        (seqN n (.under (.token (spiritP (ktC k))) (ktC k))).run ((EffI.under (.token (spiritP (ktC k))) (ktC k)).run g) := rfl
    rw [e, ih _ h.2, h.1]; omega

/-! ## 702.108 prowess -/

def noncreatureSpell (v : GV) (id : Nat) : Bool :=
  match v.stackCreature id with
  | some creature => !creature
  | none => (v.objs.find? (fun o => o.p.id == id && o.zone == .stack)).any (fun o => !o.p.isCreature)

def prowessT : KT := { flag := fProwess, pat := fun v o _ e => match e with
  | .cast sid _ ctl => if ctl == o.p.ctrl && noncreatureSpell v sid then some sid else none
  | _ => none }

def prowessE (k : Nat × Nat) : EffI := modE (fun _ => k.1) (fun _ => 1) (fun _ => 1) true

/-- THEOREM (702.108a, 601.2i): prowess triggers exactly when its controller casts a noncreature spell -/
theorem prowess_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    prowessT.pat v o p e = some x ↔ ∃ nm, e = .cast x nm o.p.ctrl ∧
      noncreatureSpell v x = true := by
  simp only [prowessT]; split
  · rename_i sid nm ctl; constructor
    · intro h; split at h
      · rename_i hc; simp at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨nm, by rw [hc.1], hc.2⟩
      · cases h
    · rintro ⟨m, hm, hf⟩; simp at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; simp [hf]
  · constructor
    · intro h; cases h
    · rintro ⟨m, rfl, _⟩; rename_i hh; exact absurd rfl (hh x m o.p.ctrl)

theorem prowess_fires_noncreature (g : Game) (o : GO) (j param spell name : Nat)
    (present : o ∈ g.objs) (faceUp : downNow g o.p.id = false) (battlefield : o.zone = .battlefield)
    (row : g.kwT[j]? = some prowessT) (keyword : (fProwess, param) ∈ kwP6 g o)
    (spellType : stackCreatureNow g spell = some false) :
    (⟨trigCtl o, (o.p.id, kwKey j param (trigCtl o) spell)⟩ : Waiting (Nat × Nat)) ∈
      ktFires g (.cast spell name o.p.ctrl) := by
  apply kt_fires_mem g _ o present faceUp (by simp [triggerFacePublic, battlefield, publicZ]) j prowessT row battlefield param keyword
  · simp [prowessT, noncreatureSpell, Game.view, spellType]
  · simp [triggerEventInRange, trigCtl, battlefield]

theorem prowess_quiet_creature (g : Game) (o : GO) (param spell name player : Nat)
    (spellType : stackCreatureNow g spell = some true) :
    prowessT.pat g.view o param (.cast spell name player) = none := by
  simp [prowessT, noncreatureSpell, Game.view, spellType]

theorem prowess_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = k.1)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((prowessE k).run g) o = ((ptI base (fun _ => []) g o).1 + 1, (ptI base (fun _ => []) g o).2 + 1) :=
  (pump_pt base k.1 _ _ g o hi hsw).1

/-! ## 702.105 dethrone -/

/-- d has the most life or is tied for it among the players still in the game -/
def mostLife (pls : List SB.Pl) (d : Nat) : Bool :=
  (pls[d]?).any fun q => pls.all fun r => r.lost || decide (r.life ≤ q.life)

def dethroneT : KT := { flag := fDethrone, pat := fun v o _ e => match e with
  | .creatureAttacksTarget a _ (.pl d) => if a == o.p.id && mostLife v.pls d then some d else none
  | _ => none }

def dethroneE (k : Nat × Nat) : EffI := .prims k.1 [.plus k.1 1]

/-- THEOREM (702.105a, 508.3a): dethrone triggers exactly when its creature attacks a player with the
most life or tied for most life; the effect puts a +1/+1 counter on it -/
theorem dethrone_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    dethroneT.pat v o p e = some x ↔ ∃ ap, e = .creatureAttacksTarget o.p.id ap (.pl x) ∧ mostLife v.pls x = true := by
  simp only [dethroneT]; split
  · rename_i a ap d; constructor
    · intro h; split at h
      · rename_i hc; simp at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨ap, by rw [hc.1], hc.2⟩
      · cases h
    · rintro ⟨q, hq, hm⟩; simp at hq; obtain ⟨rfl, rfl, rfl⟩ := hq; simp [hm]
  · constructor
    · intro h; cases h
    · rintro ⟨q, rfl, _⟩; rename_i hh; exact absurd rfl (hh o.p.id q x)

theorem dethrone_eff (k : Nat × Nat) (g : Game) (hp : present g k.1 = true) :
    (dethroneE k).run g = stampSpecialCounter
      { onObj g k.1 (fun o => { o with p := { o.p with plus := o.p.plus + 1 } }) with
        evs := g.evs ++ [.ctr k.1 1, specialCounterPlacement g k.1 .plus 1] } k.1 .plus := by
  simp [dethroneE, EffI.run, runPrims, prim, hp]

/-! ## 702.112 renown N -/

def renownT : KT := { flag := fRenown, pat := fun _ o _ e => match e with
  | .dmgPl s pl _ cmb => if s == o.p.id && cmb && !o.p.des.contains .renowned then some pl else none
  | _ => none }

/-- the source is a renowned permanent now -/
def renownedNow (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield && o.p.des.contains .renowned

/-- 702.112a/b, 603.4: "if it isn't renowned, put N +1/+1 counters on it and it becomes renowned",
the condition checked again on resolution -/
def renownE (k : Nat × Nat) : EffI := ifE (fun g => !renownedNow g k.1) (.seq (.prims k.1 [.plus k.1 (ktP k)]) (.desig k.1 .renowned true))

/-- THEOREM (702.112a): renown N triggers exactly when its creature, not renowned, deals combat damage to a player -/
theorem renown_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    renownT.pat v o p e = some x ↔ (∃ n, e = .dmgPl o.p.id x n true) ∧ o.p.des.contains .renowned = false := by
  simp only [renownT]; split
  · rename_i s pl n cmb; constructor
    · intro h; split at h
      · rename_i hc; simp at h; subst h; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨rfl, rfl⟩, hr⟩ := hc; exact ⟨⟨n, rfl⟩, hr⟩
      · cases h
    · rintro ⟨⟨m, hm⟩, hr⟩; simp at hm; obtain ⟨rfl, rfl, rfl, rfl⟩ := hm; simp_all
  · constructor
    · intro h; cases h
    · rintro ⟨⟨m, rfl⟩, _⟩; rename_i hh; exact absurd rfl (hh o.p.id x m true)

/-- THEOREM (702.112c, 603.4): of several renown triggers, one resolving while the creature is already
renowned does nothing (the first to resolve made it renowned) -/
theorem renown_later_nothing (k : Nat × Nat) (g : Game) (h : renownedNow g k.1 = true) : (renownE k).run g = g := by
  rw [renownE, ifE_run]; simp [h]

theorem renown_eff (k : Nat × Nat) (g : Game) (h : renownedNow g k.1 = false) :
    (renownE k).run g = (EffI.desig k.1 .renowned true).run (runPrims k.1 g [.plus k.1 (ktP k)]) := by
  rw [renownE, ifE_run]; simp [h, EffI.run]

/-! ## 702.100 evolve -/

def evTag : Nat := 62   -- Event.ext 62 [verb, object]: 1 evolves (702.100b), 2 trains (702.149c), 3 exploits (702.110b)

/-- x (a creature on the battlefield controlled by c, other than s) has greater power and/or toughness than s -/
def bigger (objs : List GO) (s x c : Nat) : Bool :=
  match objs.find? (fun y => y.p.id == x && y.zone == .battlefield), objs.find? (fun y => y.p.id == s && y.zone == .battlefield) with
  | some y, some z => x != s && y.p.ctrl == c && y.p.isCreature && (decide (z.p.power < y.p.power) || decide (z.p.tough < y.p.tough))
  | _, _ => false

def evolveT : KT := { flag := fEvolve, pat := fun v o _ e => match e with
  | .zone _ n _ .battlefield => if bigger v.objs o.p.id n o.p.ctrl then some n else none
  | _ => none }

/-- 702.100a/b, 603.4: the comparison is made again on resolution; the counter is put on, and the
creature "evolves" (an event abilities may trigger on) -/
def evolveE (k : Nat × Nat) : EffI :=
  ifE (fun g => bigger g.objs k.1 (ktX k) (ktC k)) (.seq (.prims k.1 [.plus k.1 1]) (logE (.ext evTag [1, (k.1 : Int)])))

/-- THEOREM (702.100a): evolve triggers exactly when a creature its controller controls enters with
greater power or toughness than it (intervening if, on the board right after the event) -/
theorem evolve_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    evolveT.pat v o p e = some x ↔ (∃ old fr, e = .zone old x fr .battlefield) ∧ bigger v.objs o.p.id x o.p.ctrl = true := by
  simp only [evolveT]; split
  · rename_i old n fr; constructor
    · intro h; split at h
      · simp at h; subst h; rename_i hc; exact ⟨⟨old, fr, rfl⟩, hc⟩
      · cases h
    · rintro ⟨⟨a, b, hh⟩, hc⟩; simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; simp [hc]
  · constructor
    · intro h; cases h
    · rintro ⟨⟨a, b, rfl⟩, _⟩; rename_i hh; exact absurd rfl (hh a x b)

/-- THEOREM (702.100a, 603.4, 702.100b): if the creature is no longer bigger on resolution nothing
happens; otherwise a +1/+1 counter and the "evolves" event -/
theorem evolve_eff (k : Nat × Nat) (g : Game) :
    (evolveE k).run g = if bigger g.objs k.1 (ktX k) (ktC k) then
      { runPrims k.1 g [.plus k.1 1] with evs := (runPrims k.1 g [.plus k.1 1]).evs ++ [.ext evTag [1, (k.1 : Int)]] } else g := by
  rw [evolveE, ifE_run]; rfl

/-! ## 702.121 melee -/

def meleeT : KT := { flag := fMelee, pat := fun _ o _ e => attackP o e }

/-- opponents c attacked with a creature this combat (508.3e events), each counted once -/
def oppsAttacked (g : Game) (c : Nat) : Nat :=
  ((sinceCombat g.evs).filterMap (fun e => match e with | .playerAttacksPlayer ap d => if ap == c then some d else none | _ => none)).eraseDups.length

def meleeE (k : Nat × Nat) : EffI := modE (fun _ => k.1) (fun g => (oppsAttacked g (ktC k) : Int)) (fun g => (oppsAttacked g (ktC k) : Int)) true

/-- THEOREM (702.121a): melee triggers exactly when its creature attacks; it gets +1/+1 for each
opponent its controller attacked with a creature this combat, counted on resolution -/
theorem melee_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    meleeT.pat v o p e = some x ↔ e = .attacks o.p.id ∧ x = o.p.id := attackP_iff o e x

theorem melee_eff (base : Nat → Int × Int) (k : Nat × Nat) (g : Game) (o : GO) (hi : o.p.id = k.1)
    (hsw : CovW1c_K07.on (dsAll g) .ptSwitch o.p.id = []) :
    ptI base (fun _ => []) ((meleeE k).run g) o =
      ((ptI base (fun _ => []) g o).1 + oppsAttacked g (ktC k), (ptI base (fun _ => []) g o).2 + oppsAttacked g (ktC k)) :=
  (pump_pt base k.1 _ _ g o hi hsw).1

/-! ## 702.149 training -/

def powOf (objs : List GO) (i : Nat) : Nat := ((objs.find? (fun y => y.p.id == i)).map (·.p.power)).getD 0

/-- another creature with greater power attacks in this combat's declaration -/
def strongerAtk (v : GV) (o : GO) : Bool :=
  (sinceCombat v.evs).any fun e => match e with | .attacks b => b != o.p.id && decide (o.p.power < powOf v.objs b) | _ => false

def trainingT : KT := { flag := fTraining, pat := fun v o _ e => guard (fun _ => strongerAtk v o) (attackP o e) }

/-- 702.149a/c: a +1/+1 counter, and the creature "trains" (event) -/
def trainingE (k : Nat × Nat) : EffI := .seq (.prims k.1 [.plus k.1 1]) (logE (.ext evTag [2, (k.1 : Int)]))

/-- THEOREM (702.149a): training triggers exactly when its creature attacks together with another
attacking creature with greater power (this combat's declarations) -/
theorem training_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    trainingT.pat v o p e = some x ↔ (e = .attacks o.p.id ∧ x = o.p.id) ∧ strongerAtk v o = true := by
  simp only [trainingT]; rw [guard_iff, attackP_iff]

/-- THEOREM (702.149a, 702.149c): the counter goes on and the "trains" event is logged -/
theorem training_eff (k : Nat × Nat) (g : Game) :
    (trainingE k).run g = { runPrims k.1 g [.plus k.1 1] with evs := (runPrims k.1 g [.plus k.1 1]).evs ++ [.ext evTag [2, (k.1 : Int)]] } := rfl

/-! ## 702.32 fading N (counters kept in Perm.ctrs) -/

def CKfade : Nat := 40
def CKtime : Nat := 4

def fadingT : KT := { flag := fFading, pat := fun v o _ e => upkP v o e }

def ctrsOf (g : Game) (i k : Nat) : Nat := ((g.objs.find? (fun y => y.p.id == i && y.zone == .battlefield)).map (fun y => y.p.ctrs.count k)).getD 0

/-- 702.32a: "remove a fade counter from this permanent; if you can't, sacrifice it" (on resolution) -/
def fadingE (k : Nat × Nat) : EffI := .look (fun g => ctrsOf g k.1 CKfade) (fun n => if n = 0 then .sacrifice k.1 else .prims k.1 [.unctr k.1 CKfade 1])

/-- THEOREM (702.32a): fading triggers exactly at the beginning of its controller's upkeep -/
theorem fading_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    fadingT.pat v o p e = some x ↔ ∃ ap, e = .begin 1 ap ∧ v.onTurn ap o.p.ctrl = true ∧ x = o.p.id :=
  upkP_iff v o e x

/-- THEOREM (702.32a): with no fade counter left it is sacrificed, else one is removed -/
theorem fading_eff (k : Nat × Nat) (g : Game) :
    (fadingE k).run g = if ctrsOf g k.1 CKfade = 0 then sacZ g k.1 id else runPrims k.1 g [.unctr k.1 CKfade 1] := by
  simp only [fadingE, EffI.run]; split <;> rfl

/-! ## 702.92 living weapon, 702.182 job select -/

def livingWeaponT : KT := { flag := fLivingWeapon, pat := fun _ o _ e => etbP o e }
def jobSelectT : KT := { flag := fJobSelect, pat := fun _ o _ e => etbP o e }

/-- the 0/0 black Phyrexian Germ / the 1/1 colorless Hero (card data: subtype codes) -/
def germP (c : Nat) : SB.Perm := { id := 0, ctrl := c, tough := 0, damage := 0, dt := false, legend := false, name := 0, power := 0, creatureOrBattle := true, color := 2 ^ SB.Col.black }
def heroP (c : Nat) : SB.Perm := { id := 0, ctrl := c, tough := 1, damage := 0, dt := false, legend := false, name := 0, power := 1, creatureOrBattle := true }

/-- "create the token, then attach this Equipment to it" (bind: the token's id) -/
def livingWeaponE (k : Nat × Nat) : EffI := .bind (.under (.token (germP (ktC k))) (ktC k)) (fun n => .attach k.1 n)
def jobSelectE (k : Nat × Nat) : EffI := .bind (.under (.token (heroP (ktC k))) (ktC k)) (fun n => .attach k.1 n)

/-- THEOREM (702.92a, 702.182a): both trigger exactly when the Equipment enters -/
theorem livingWeapon_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    livingWeaponT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x
theorem jobSelect_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    jobSelectT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x

/-- THEOREM (702.92a, 702.182a): the Equipment is attached to the token just created (the new object's id is g.fresh, 111.1) -/
theorem livingWeapon_eff (k : Nat × Nat) (g : Game) :
    (livingWeaponE k).run g = attachG ((EffI.under (.token (germP (ktC k))) (ktC k)).run g) k.1 g.fresh := rfl
theorem jobSelect_eff (k : Nat × Nat) (g : Game) :
    (jobSelectE k).run g = attachG ((EffI.under (.token (heroP (ktC k))) (ktC k)).run g) k.1 g.fresh := rfl

/-! ## 702.147 decayed (the triggered half) -/

def decayedT : KT := { flag := fDecayed, pat := fun _ o _ e => attackP o e }

/-- 702.147a: "sacrifice it at end of combat": a delayed trigger (603.7) on the end of combat step's
begin event (step code 8), whose key is the same row with parameter 1 (= the delayed part) -/
def decayedE (k : Nat × Nat) : EffI :=
  if ktP k = 1 then .sacrifice k.1
  else .delay k.1 (ktC k) (kwKey (ktJ k) 1 (ktC k) k.1) ⟨.once, none⟩ (fun e => match e with | .begin 8 _ => true | _ => false)

/-- THEOREM (702.147a): decayed's trigger fires exactly when its creature attacks -/
theorem decayed_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    decayedT.pat v o p e = some x ↔ e = .attacks o.p.id ∧ x = o.p.id := attackP_iff o e x

/-- the end-of-combat pattern (603.7b: the end of combat step's begin event, step code 8) -/
def eocPat : Event → Bool := fun e => match e with | .begin 8 _ => true | _ => false

/-- THEOREM (702.147a, 603.7a/b): its effect creates one delayed trigger, triggering only the next
time an end of combat step begins, whose own effect sacrifices the creature -/
theorem decayed_eff (k : Nat × Nat) (g : Game) (h0 : ktP k = 0) (hj : ktJ k < 64) (hc : ktC k < 64) :
    (decayedE k).run g = (EffI.delay k.1 (ktC k) (kwKey (ktJ k) 1 (ktC k) k.1) ⟨.once, none⟩ eocPat).run g ∧
    ((decayedE k).run g).dnew = g.dnew ++ [DT.mk (ktC k) k.1 (kwKey (ktJ k) 1 (ktC k) k.1) .once none 0 g.cleanups g.evs.length eocPat] ∧
    decayedE (k.1, kwKey (ktJ k) 1 (ktC k) k.1) = .sacrifice k.1 := by
  have e1 : (decayedE k).run g = (EffI.delay k.1 (ktC k) (kwKey (ktJ k) 1 (ktC k) k.1) ⟨.once, none⟩ eocPat).run g := by
    rw [decayedE, if_neg (by omega)]; rfl
  refine ⟨e1, by rw [e1]; rfl, ?_⟩
  have := (kwKey_dec k.1 (ktJ k) 1 (ktC k) k.1 hj (by decide) hc).2.2.2.2.1
  simp [decayedE, this]

/-! ## 702.40 storm, 702.69 gravestorm, 702.60 ripple, 702.43 modular, 702.58 graft, 702.63 vanishing:
the trigger half and "each instance triggers separately" -/

/-- "when you cast this spell": a spell's own cast (functions on the stack, 702.40a/702.69a/702.60a) -/
def castSelfP (o : GO) : Event → Option Nat
  | .cast sid _ _ => if sid == o.p.id then some sid else none
  | _ => none

private def beforeCast (v : GV) (spell : Nat) : List Event :=
  (v.evs.drop v.tst).takeWhile fun
    | .cast id _ _ => id != spell
    | _ => true

/-- Count completed casts before this spell in the current turn.
Resolution can happen much later, after more spells have been cast. -/
def earlierCasts (v : GV) (spell : Nat) : Nat :=
  ((beforeCast v spell).filter fun
    | .cast _ _ _ => true
    | _ => false).length

def stormT : KT := { flag := fStorm, zone := .stack, pat := fun v o _ e =>
  (castSelfP o e).map (earlierCasts v) }

def earlierGraves (v : GV) (spell : Nat) : Nat :=
  (beforeCast v spell).countP battlefieldToGraveyard + sbaGraveyardCount v.ext v.cleanups

def gravestormT : KT where
  flag := fGravestorm
  zone := .stack
  pat := fun v o _ e => (castSelfP o e).map (earlierGraves v)

def fReplicate : Nat := CR.GameValidStack.replicateFlag

/-- Each replicate instance names its own additional-cost index. The cast
can pay that index repeatedly while ordinary additions stay single-use. -/
def replicateRules (rules : Rules) (indices : Nat → List Nat) : Rules :=
  { rules with repeatAdd := fun name index => rules.repeatAdd name index || (indices name).contains index }

def replicateT : KT where
  flag := fReplicate
  zone := .stack
  pat := fun view object index event => do
    let spell ← castSelfP object event
    let times := (view.paidAdditions spell).count index
    if times = 0 then none else some times

theorem replicate_per_instance (v : GV) (o : GO) (index name player : Nat) :
    replicateT.pat v o index (.cast o.p.id name player) =
      if (v.paidAdditions o.p.id).count index = 0 then none
      else some ((v.paidAdditions o.p.id).count index) := by
  simp [replicateT, castSelfP]

def conspireT : KT where
  flag := CR.GameValidStack.conspireFlag
  zone := .stack
  pat := fun view object index event => do
    let spell ← castSelfP object event
    if (view.paidAdditions spell).contains index then some 1 else none

theorem conspire_per_instance (v : GV) (o : GO) (index name player : Nat) :
    conspireT.pat v o index (.cast o.p.id name player) =
      (if (v.paidAdditions o.p.id).contains index then some 1 else none) := by
  simp [conspireT, castSelfP]

/-- 702.144a: an optional copy trigger, with its opponent choice
supplied when the waiting ability resolves. -/
def demonstrateT : KT where
  flag := CR.GameValidStack.demonstrateFlag
  zone := .stack
  pat := fun _ object _ event => (castSelfP object event).map (fun _ => 0)

def chooseDemonstrate (spell ability : Nat) (opponent : Option Nat) : SAct :=
  { e := fun player g tag =>
      if tag = CR.GameValidStack.demonstrateChoiceTag then
        let choice := (opponent.map Int.ofNat).getD (-1)
        [Int.ofNat spell, Int.ofNat ability, Int.ofNat player, choice] :: g.ext tag
      else g.ext tag }

theorem demonstrate_triggers_on_cast (v : GV) (o : GO) (index name player : Nat) :
    demonstrateT.pat v o index (.cast o.p.id name player) = some 0 := by
  simp [demonstrateT, castSelfP]

def rippleT : KT := { flag := fRipple, zone := .stack, pat := fun _ o _ e => castSelfP o e }
def modularT : KT := { flag := fModular, pat := fun _ o _ e => diesP o e }
def graftT : KT := { flag := fGraft, pat := fun v o _ e => match e with
  | .zone _ n _ .battlefield => if n != o.p.id && (v.objs.any fun y => y.p.id == n && y.p.isCreature) then some n else none
  | _ => none }
def vanishingT : KT := { flag := fVanishing, pat := fun v o _ e => if o.p.ctrs.contains CKtime then upkP v o e else none }

def vanishingUpkeepE (key : Nat × Nat) : EffI :=
  .prims key.1 [.unctr key.1 CKtime 1]

/-- The separate sacrifice trigger tests the counter event itself.
Later changes to the number of counters do not undo the trigger. -/
def vanishingLastT : KT := { flag := fVanishing, pat := fun _ o _ e => match e with
  | .ext tag [id, kind, old, 0] =>
    if tag == counterPlacementEventTag && id == (o.p.id : Int) &&
        kind == (CKtime : Int) && decide (0 < old) then some o.p.id else none
  | _ => none }

def vanishingLastE (key : Nat × Nat) : EffI := .sacrifice key.1

theorem vanishingLast_matches (g : Game) (o : GO) (parameter amount : Nat)
    (nonempty : ctrsAt g o.p.id CKtime ≠ 0) (all : ctrsAt g o.p.id CKtime ≤ amount) :
    vanishingLastT.pat g.view o parameter (namedCounterRemoval g o.p.id CKtime amount) = some o.p.id := by
  have positive : 0 < ctrsAt g o.p.id CKtime := by omega
  simp [vanishingLastT, namedCounterRemoval, Nat.sub_eq_zero_of_le all, positive]

/-- THEOREM (702.40b, 702.69b, 702.60b, 702.43b, 702.58b, 702.63c, 702.112c, 702.24b-style): for a
row whose condition matched the event, an object gives exactly as many triggers as it has instances
of the keyword: each instance triggers (and resolves) separately -/
theorem each_separately (g : Game) (e : Event) (o : GO) (j : Nat) (t : KT) (x : Nat)
    (hs : ktEvents g t e = [e]) (within : triggerEventInRange g o e = true) (hall : ∀ p, t.pat g.view o p e = some x) :
    (chunk g e o j t).length = ((ktInstances g o t).filter (fun v => v.1 == t.flag)).length :=
  kt_each g e o j t hs within (fun p => by rw [hall p]; rfl)

theorem castSelf_iff (o : GO) (e : Event) (x : Nat) : castSelfP o e = some x ↔ (∃ nm c, e = .cast o.p.id nm c) ∧ x = o.p.id := by
  unfold castSelfP; split
  · rename_i sid nm c; constructor
    · intro h; split at h <;> simp_all
    · rintro ⟨⟨a, b, h⟩, rfl⟩; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  · constructor
    · intro h; cases h
    · rintro ⟨⟨a, b, rfl⟩, rfl⟩; rename_i hh; exact absurd rfl (hh o.p.id a b)

/-- THEOREM (702.40a/b, 702.69a/b, 702.60a/b, 113.6k): storm, gravestorm and ripple function on the
stack: a spell triggers them exactly when it is cast, once per instance, controlled by its controller -/
theorem castSelf_fires (t : KT) (ht0 : t.zone = .stack) (hpat : ∀ v o p e, t.pat v o p e = castSelfP o e)
    (g : Game) (j : Nat) (ht : g.kwT[j]? = some t) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .stack)
    (hd : downNow g o.p.id = false) (nm c : Nat) :
    (chunk g (.cast o.p.id nm c) o j t).length = ((kwP6 g o).filter (fun v => v.1 == t.flag)).length ∧
    List.Sublist (chunk g (.cast o.p.id nm c) o j t) (ktFires g (.cast o.p.id nm c)) ∧ trigCtl o = o.p.ctrl := by
  refine ⟨?_, kt_chunk_sub g _ o ho hd (by simp [triggerFacePublic, hz, publicZ]) j t ht (hz.trans ht0.symm),
    by simp [trigCtl, hz]⟩
  simpa [ktInstances, onBf, hz] using
    (each_separately g (.cast o.p.id nm c) o j t o.p.id rfl (by simp [triggerEventInRange])
      (fun p => by rw [hpat, castSelf_iff]; exact ⟨⟨nm, c, rfl⟩, rfl⟩))

end CR.CovW3_K21
