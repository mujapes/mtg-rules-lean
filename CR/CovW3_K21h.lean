import CR.CovW3_K21
import CR.ActEv
/-!
# W3d: abilities that read their own stack entry (Game.cur): mentor (702.134a/c), haunt (702.55a-c),
# modular (702.43a), backup (702.165a)

W3d hub: just before the effect of an ability on the stack runs, the loop records the entry and its targets that are
still legal (GameValidStackP6.curSet: Game.cur = (entry key, legal targets), 608.2b). An effect reads it
as it resolves (EffI.look), so a triggered keyword can act on its own chosen target (spells do not get
the record: their effects are given with their targets by card data, Rules.effMX).
-/
namespace CR.CovW3_K21h
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21 CR.GameValidStack

/-- the first object target of the resolving entry still legal (+1; 0 = none) -/
def curObj (g : Game) : Nat :=
  match g.cur with
  | some (_, ts) => match ts.find? (fun t => match t with | .obj _ => true | _ => false) with
      | some (.obj i) => i + 1
      | _ => 0
  | none => 0

theorem curObj_of (g : Game) (k : Nat × Nat) (t : Nat) (rest : List Tgt) (h : g.cur = some (k, .obj t :: rest)) :
    curObj g = t + 1 := by
  simp [curObj, h]

/-! ## 702.134 mentor -/

def fMentor : Nat := 236
def mentorT : KT := { flag := fMentor, pat := fun _ o _ e => attackP o e }

/-- 702.134a/c: a +1/+1 counter on the target (if still legal), then "mentors" (ActEv code 19) -/
def mentorE (k : Nat × Nat) : EffI :=
  .look curObj fun c => if c = 0 then .prims 0 [] else .seq (.prims k.1 [.plus (c - 1) 1]) (ActEv.actEv 19 k.1 c)

/-- THEOREM (702.134a): mentor triggers exactly when its creature attacks -/
theorem mentor_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    mentorT.pat v o p e = some x ↔ e = .attacks o.p.id ∧ x = o.p.id := attackP_iff o e x

/-- THEOREM (702.134a, 702.134c, 608.2b): resolving with its target t still legal, the effect puts a
+1/+1 counter on t and then the source "mentors" t (event [19, source, t + 1]); with no legal target
left it does nothing -/
theorem mentor_eff (k : Nat × Nat) (g : Game) (t : Nat) (rest : List Tgt) (h : g.cur = some (k, .obj t :: rest)) :
    (mentorE k).run g = (ActEv.actEv 19 k.1 (t + 1)).run (runPrims k.1 g [.plus t 1]) := by
  simp only [mentorE, EffI.run, curObj_of g k t rest h]; simp [EffI.run]

theorem mentor_none (k : Nat × Nat) (g : Game) (h : curObj g = 0) : (mentorE k).run g = g := by
  simp [mentorE, EffI.run, h, runPrims]

/-! ## 702.55 haunt -/

def fHaunt : Nat := 210
def hauntTag : Nat := 86   -- R8: was 69 (collided with the layer store Game.lsTag)

/-- "When this permanent is put into a graveyard from the battlefield" (subject: the card's new id) -/
def hauntT : KT := { flag := fHaunt, pat := fun _ o _ e => diesP o e }

/-- 702.55a/b: exile it (the card in the graveyard) haunting the target creature: the link [exiled card,
creature] (ext 69) -/
def hauntE (k : Nat × Nat) : EffI :=
  .look curObj fun c => if c = 0 then .prims 0 [] else
    .bind (.move (ktX k) .exile) fun n =>
      .book (fun g => Ext.put g hauntTag [(n : Int), ((c - 1 : Nat) : Int)]) (Ext.put_book hauntTag (fun _ => [(n : Int), ((c - 1 : Nat) : Int)]))

/-- 702.55b: the creature the card n haunts -/
def haunts (ext : Nat → List (List Int)) (n : Nat) : Option Nat :=
  ((ext hauntTag).reverse.find? (fun r => r.head? == some (n : Int))).bind fun r => (r[1]?).map Int.toNat

/-- THEOREM (702.55a): haunt triggers exactly when its permanent is put into a graveyard from the
battlefield (looked back), referring to the card in the graveyard -/
theorem haunt_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    hauntT.pat v o p e = some x ↔ e = .zone o.p.id x .battlefield .graveyard := diesP_iff o e x

/-- THEOREM (702.55a, 702.55b): with its target creature t still legal, the card is exiled (a new
object, id = the object counter) and it haunts t (the link it records names t) -/
theorem haunt_eff (k : Nat × Nat) (g : Game) (t : Nat) (rest : List Tgt) (h : g.cur = some (k, .obj t :: rest)) :
    (hauntE k).run g = Ext.put ((EffI.move (ktX k) .exile).run g) hauntTag [(g.fresh : Int), (t : Int)] ∧
    haunts ((hauntE k).run g).ext g.fresh = some t := by
  have e1 : (hauntE k).run g = Ext.put ((EffI.move (ktX k) .exile).run g) hauntTag [(g.fresh : Int), (t : Int)] := by
    simp only [hauntE, EffI.run, curObj_of g k t rest h]; simp [EffI.run]
  refine ⟨e1, ?_⟩
  rw [e1]; simp [haunts, Ext.put, hauntTag]

/-- 702.55c: a haunt card's ability that refers to the creature it haunts functions in exile: a
keyword row with zone .exile reading the link (example: "when the creature it haunts dies") -/
def hauntedDiesT (f : Nat) : KT := { flag := f, zone := .exile, pat := fun v o _ e => match e with
  | .zone old new .battlefield .graveyard => if haunts v.ext o.p.id == some old then some new else none
  | _ => none }

/-- THEOREM (702.55c, 113.6k): such an ability of a card in exile triggers when the creature it haunts
dies, controlled by the card's owner (trigCtl in exile) -/
theorem haunted_dies (f : Nat) (g : Game) (j : Nat) (ht : g.kwT[j]? = some (hauntedDiesT f)) (o : GO) (ho : o ∈ g.objs)
    (hz : o.zone = .exile) (hd : downNow g o.p.id = false) (p : Nat) (hp : (f, p) ∈ kwP6 g o)
    (c n : Nat) (hh : haunts g.ext o.p.id = some c)
    (within : triggerEventInRange g o (.zone c n .battlefield .graveyard) = true) :
    (⟨o.owner, (o.p.id, kwKey j p o.owner n)⟩ : Waiting (Nat × Nat)) ∈ ktFires g (.zone c n .battlefield .graveyard) := by
  have hc : trigCtl o = o.owner := trigCtl_other o (by rw [hz]; decide) (by rw [hz]; decide)
  have := kt_fires_mem g (.zone c n .battlefield .graveyard) o ho hd (by simp [triggerFacePublic, hz, publicZ]) j (hauntedDiesT f) ht hz p hp n (by simp [hauntedDiesT, Game.view, hh]) within
  rw [hc] at this; exact this

/-! ## 702.43 modular N -/

/-- the dies trigger with the number of +1/+1 counters it had (last known information: the event is
looked back at, so o is the permanent as it last existed) as its subject -/
def modularDT : KT := { flag := fModular, pat := fun _ o _ e => (diesP o e).map fun _ => o.p.plus }

/-- 702.43a: "you may put a +1/+1 counter on target artifact creature for each +1/+1 counter on this
permanent" (the choice: Game.picks key = the trigger's key, 1 = yes) -/
def modularE (k : Nat × Nat) : EffI :=
  .look curObj fun c => .look (fun g => g.picks (ktC k, k.2)) fun b =>
    if c = 0 ∨ b ≠ 1 then .prims 0 [] else .prims k.1 [.plus (c - 1) (ktX k)]

/-- 702.43a (static half): card data for the entry rule: the sum of its modular instances -/
def modularEnt (o : GO) : Nat := ((o.p.kwp.filter (·.1 == fModular)).map (·.2)).sum

/-- THEOREM (702.43a, 614.1c): with the modular entry rule, a permanent entering the battlefield (by any
means: Game.entO) enters with N more +1/+1 counters -/
theorem modular_enters (g : Game) (o : GO) (p : SB.Perm) (h : g.entP1 = modularEnt) :
    (entO g o .battlefield p).plus = p.plus + modularEnt o := by
  simp [entO, h]

/-- THEOREM (702.43a, 603.10a): the dies trigger fires exactly when its permanent is put into a graveyard
from the battlefield, carrying the number of +1/+1 counters it had then -/
theorem modular_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    modularDT.pat v o p e = some x ↔ (∃ n, e = .zone o.p.id n .battlefield .graveyard) ∧ x = o.p.plus := by
  simp only [modularDT]
  cases h : diesP o e with
  | none => simp; intro n he; rw [(diesP_iff o e n).mpr he] at h; cases h
  | some n => simp; exact ⟨fun hx => ⟨⟨n, (diesP_iff o e n).mp h⟩, hx.symm⟩, fun ⟨_, hx⟩ => hx.symm⟩

/-- THEOREM (702.43a): if its controller chooses to, the target artifact creature t (still legal) gets
that many +1/+1 counters -/
theorem modular_eff (k : Nat × Nat) (g : Game) (t : Nat) (rest : List Tgt) (h : g.cur = some (k, .obj t :: rest))
    (hp : g.picks (ktC k, k.2) = 1) : (modularE k).run g = runPrims k.1 g [.plus t (ktX k)] := by
  simp [modularE, EffI.run, curObj_of g k t rest h, hp]

/-! ## 702.165 backup N -/

def fBackup : Nat := 242
def backupT : KT := { flag := fBackup, pat := fun _ o _ e => etbP o e }

/-- 702.165a: N +1/+1 counters on the target; if it is another creature, it also gains the keyword
abilities kb printed below backup (card data) until end of turn (a layer-6 entry, 613.1f) -/
def backupE (kb : Nat) (k : Nat × Nat) : EffI :=
  .look curObj fun c => if c = 0 then .prims 0 [] else
    .seq (.prims k.1 [.plus (c - 1) (ktP k)])
      (if c - 1 = k.1 then .prims 0 [] else
        .book (fun g => { g with kweffs := g.kweffs ++ [⟨c - 1, ⟨.ability, g.fresh, 0, 0, fun x => x ||| kb⟩, .eot, g.cleanups, fun l => l⟩] })
          (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

/-- THEOREM (702.165a): backup triggers exactly when its creature enters -/
theorem backup_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    backupT.pat v o p e = some x ↔ ∃ old fr, e = .zone old o.p.id fr .battlefield ∧ x = o.p.id := etbP_iff o e x

/-- THEOREM (702.165a): on its target t (still legal): N +1/+1 counters; when t is another creature, also
the layer-6 entry granting the abilities until end of turn; when t is the source itself, only the counters -/
theorem backup_eff (kb : Nat) (k : Nat × Nat) (g : Game) (t : Nat) (rest : List Tgt) (h : g.cur = some (k, .obj t :: rest)) :
    (t = k.1 → (backupE kb k).run g = runPrims k.1 g [.plus t (ktP k)]) ∧
    (t ≠ k.1 → ((backupE kb k).run g).kweffs = (runPrims k.1 g [.plus t (ktP k)]).kweffs ++
        [⟨t, ⟨.ability, (runPrims k.1 g [.plus t (ktP k)]).fresh, 0, 0, fun x => x ||| kb⟩, .eot, (runPrims k.1 g [.plus t (ktP k)]).cleanups, fun l => l⟩]) := by
  refine ⟨fun he => ?_, fun hne => ?_⟩
  · simp [backupE, EffI.run, curObj_of g k t rest h, he, runPrims]
  · simp [backupE, EffI.run, curObj_of g k t rest h, hne]

def fEvoke : Nat := 249

/-- A completed cast records the selected alternative cost on the
spell's identity. Multiple evoke costs can be registered for a card. -/
def evokeRules (rules : Rules) (indices : Nat → List Nat) : Rules :=
  { rules with castExt := fun name alt spell => rules.castExt name alt spell ++
      if alt.any ((indices name).contains ·) then [(evokePaidTag, [(spell : Int)])] else [] }

def evokeT : KT where
  flag := fEvoke
  pat := fun view object _ event => match event with
    | .zone spell entrant .stack .battlefield =>
      if entrant == object.p.id && (view.ext evokePaidTag).contains [(spell : Int)]
      then some entrant else none
    | _ => none

def evokeE (key : Nat × Nat) : EffI := .sacrifice key.1

theorem evoke_paid_entry (view : GV) (object : GO) (parameter spell : Nat)
    (paid : [(spell : Int)] ∈ view.ext evokePaidTag) :
    evokeT.pat view object parameter (.zone spell object.p.id .stack .battlefield) = some object.p.id := by
  simp [evokeT, paid]

theorem evoke_unpaid_entry (view : GV) (object : GO) (parameter spell : Nat)
    (unpaid : [(spell : Int)] ∉ view.ext evokePaidTag) :
    evokeT.pat view object parameter (.zone spell object.p.id .stack .battlefield) = none := by
  simp [evokeT, unpaid]

end CR.CovW3_K21h
