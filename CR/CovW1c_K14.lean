import CR.KwR110a
import CR.GameValidStackP3
import CR.CovW1b_K14
/-!
# W1c K14 (B6): mutate resolution as a merge on the loop's own path

The obstacle recorded by W1b: the finishSpell entry hook's frame (EntOnly) cannot move the spell into
the component zone. On the loop's path no hook is needed: a resolving spell's effect runs while the
spell is still on the stack and its card then goes to the destination the card data gives
(`leaveStack`/`moveStackObj`, which keeps every GO field it does not set). So a mutating creature
spell with a legal target t resolves as:
  1. `markE s t` (EffI.gen, Kept): the spell object s on the stack becomes a component of t
     (GO.partOf := t, W1b);
  2. `topE s t` when it goes on top (EffI.gen, Kept): t takes the spell's characteristics, keeping its
     own id, controller, damage, counters, tapped status, attachment and timestamp (731.2);
  3. destination `.phased` (the component zone): the card leaves the stack into the component zone,
     still a component of t; it never enters the battlefield (702.140c).
Theorems quantified over every game, spell and target.
-/
namespace CR.CovW1c_K14
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 1: the spell object becomes a component of t -/
def markH (s t : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == s && o.zone == .stack then { o with partOf := some t }
  else if o.p.id == t && onBf o then
    match g.objs.find? (fun candidate => candidate.p.id == s && candidate.zone == .stack) with
    | none => o
    | some component =>
      { o with
        cmdr := o.cmdr <|> component.cmdr
        cvo := some (o.cvo.getD o.p)
        p := { o.p with kw := kwWear (o.p.kw ||| component.p.kw) o.p.kw } }
  else o

theorem markH_kept (s t : Nat) (g : Game) : Kept (markH s t g) := fun o => by
  unfold markH
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def mutateEvent (target : Nat) : Event := .ext 7310 [target]

def mutatesPat : GPat := fun source event =>
  match event with
  | .ext 7310 [target] => target == (source.p.id : Int)
  | _ => false

private def markBook (s t : Nat) (g : Game) : Game :=
  let merged := StickerComponent.merge .stack s t g
  if StickerComponent.canAdopt g .stack s t then
    { merged with evs := merged.evs ++ [mutateEvent t] }
  else merged

private theorem markBook_only (s t : Nat) : BookOnly (markBook s t) := by
  intro g
  have keeps := StickerComponent.merge_book .stack s t g
  unfold markBook
  dsimp only
  split <;> exact keeps

def markE (s t : Nat) : EffI :=
  .gen (markH s t) (markBook s t) (markH_kept s t) (markBook_only s t)

/-- 731.2: the merged permanent's characteristics when the spell goes on top: the spell's
characteristics with the permanent's own id, controller, damage, counters, tapped status,
attachment and timestamp (it is the same object, 731.2/702.140c) -/
def mergeP (top o : SB.Perm) : SB.Perm :=
  { top with id := o.id, ctrl := o.ctrl, damage := o.damage, dt := o.dt, tapped := o.tapped,
             plus := o.plus, minus := o.minus, ctrs := o.ctrs, attached := o.attached, ts := o.ts,
             loyalty := o.loyalty, defense := o.defense, kwc := o.kwc, des := o.des, bctl := o.bctl,
             kw := kwWear (top.kw ||| o.kw) o.kw }

/-- the spell on the stack (its record) -/
def stackRec (g : Game) (s : Nat) : Option SB.Perm :=
  (g.objs.find? (fun o => o.p.id == s && o.zone == .stack)).map (·.p)

def topH (s t : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == t && o.zone == .battlefield then
    match stackRec g s with
    | some sp => { o with p := mergeP sp o.p, cvo := some (o.cvo.getD o.p) }
    | none => o
  else o

theorem topH_kept (s t : Nat) (g : Game) : Kept (topH s t g) := fun o => by
  unfold topH; split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def topE (s t : Nat) : EffI :=
  .gen (topH s t) (CovW1b_K14.recordMergedTop t s) (topH_kept s t)
    (CovW1b_K14.recordMergedTop_book t s)

/-- the mutating spell's effect: merge, on top (over) or under -/
def mutateE (s t : Nat) (over : Bool) : EffI :=
  if over then .seq (markE s t) (topE s t) else markE s t

theorem markE_run (s t : Nat) (g : Game) :
    (markE s t).run g = { markBook s t g with objs := g.objs.map (markH s t g) } := rfl

theorem mutateE_stickers (s t : Nat) (over : Bool) (g : Game)
    (legal : StickerComponent.canAdopt g .stack s t = true) :
    ((mutateE s t over).run g).ext StickerTrace.tag =
      StickerComponent.mergeRows g s t := by
  have rows := StickerComponent.merge_rows .stack s t g legal
  have distinct : StickerTrace.tag ≠ CovW1b_K14.mergeTopTag := by decide
  cases over
  · change (markBook s t g).ext StickerTrace.tag = _
    simpa [markBook, legal] using rows
  · change (CovW1b_K14.recordMergedTop t s ((markE s t).run g)).ext StickerTrace.tag = _
    simpa [CovW1b_K14.recordMergedTop, distinct, markE_run, markBook, legal] using rows

theorem mutate_logs_once (s t : Nat) (over : Bool) (g : Game)
    (legal : StickerComponent.canAdopt g .stack s t = true) :
    ((mutateE s t over).run g).evs = g.evs ++ [mutateEvent t] := by
  cases over
  · change (markBook s t g).evs = _
    simp [markBook, legal]
  · change (CovW1b_K14.recordMergedTop t s ((markE s t).run g)).evs = _
    simp [CovW1b_K14.recordMergedTop, markE_run, markBook, legal]

theorem mutate_pattern_own (source : GO) : mutatesPat source (mutateEvent source.p.id) = true := by
  simp [mutatesPat, mutateEvent]

/-- A mutate ability uses the ordinary post-event trigger collection,
including range restrictions and the permanent's current abilities. -/
theorem mutate_ability_fires (abil : GO → List GPat) (before after : Game) (source : GO)
    (present : source ∈ after.objs) (abilities : hasAbil after source = true)
    (slot : Nat) (printed : (abil source)[slot]? = some mutatesPat)
    (enabled : trigHas after source slot = true)
    (range : triggerEventInRange after source (mutateEvent source.p.id) = true) :
    (⟨source.p.ctrl, (source.p.id, 2 * slot + 2)⟩ : Waiting (Nat × Nat)) ∈
      fires abil before after (mutateEvent source.p.id) := by
  exact KwR110a.fires_ext abil before after source present abilities slot mutatesPat printed enabled
    7310 [source.p.id] (mutate_pattern_own source) range

theorem mutate_pattern_other (source : GO) (target : Nat) (other : source.p.id ≠ target) :
    mutatesPat source (mutateEvent target) = false := by
  simp [mutatesPat, mutateEvent]
  omega

/-- 702.140a: target a non-Human creature with the same owner as
the mutating spell. The normal target rules still apply. -/
def mutateTargetLegal (human : Nat) (legal : Game → Tgt → Bool) (g : Game) (s t : Nat) : Bool :=
  (objById g s).any (fun spell => spell.zone == .stack &&
    (findBf g t).any fun target =>
      let types := UNow.tyU g.tbase g target
      target.owner == spell.owner && types.cre && !types.subs.contains human &&
        legalG legal g s (.obj t))

/-- 702.140b/c: an illegal mutate target falls back to an ordinary
permanent spell. A successful merge moves its component into the
engine's component representation without a battlefield entry. -/
def resolveMutate (human : Nat) (legal : Game → Tgt → Bool) (s t : Nat) (over : Bool) (state : WG) : WG :=
  if mutateTargetLegal human legal state.g s t then
    leaveRaw { state with g := (mutateE s t over).run state.g } s .phased
  else leaveStack state s .battlefield

theorem illegal_mutate_enters_ordinary (human : Nat) (legal : Game → Tgt → Bool) (s t : Nat)
    (over : Bool) (state : WG) (illegal : mutateTargetLegal human legal state.g s t = false) :
    resolveMutate human legal s t over state = leaveStack state s .battlefield := by
  simp [resolveMutate, illegal]

theorem mutate_never_separately_enters (human : Nat) (legal : Game → Tgt → Bool) (s t : Nat)
    (over : Bool) (state : WG) (valid : mutateTargetLegal human legal state.g s t = true) :
    resolveMutate human legal s t over state =
      leaveRaw { state with g := (mutateE s t over).run state.g } s .phased := by
  simp [resolveMutate, valid]

/-- SCHEMA (608.3d, 702.140c, 731.1): after the mutating spell's effect, its card leaves the stack into
the component zone (never the battlefield) as a component of the target t; t stays the same object on
the battlefield (same id, zone) -/
theorem merge_component (s t : Nat) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == s && o.zone == .stack) = some o) (hts : t ≠ s) :
    let g1 := (markE s t).run g
    ∃ y ∈ (moveStackObj g1 s .phased).objs, y.zone = .phased ∧ y.partOf = some t ∧
      (∀ x ∈ g.objs, x.p.id = t → x.zone = .battlefield → ∃ x' ∈ (moveStackObj g1 s .phased).objs, x'.p.id = t ∧ x'.zone = .battlefield) := by
  intro g1
  have hz : o.zone = .stack := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hid : o.p.id = s := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hm : markH s t g o = { o with partOf := some t } := by simp [markH, hid, hz]
  have hf1 : g1.objs.find? (fun o => o.p.id == s && o.zone == .stack) = some { o with partOf := some t } := by
    show (g.objs.map (markH s t g)).find? _ = _
    rw [List.find?_map]
    have : (g.objs.find? ((fun o => o.p.id == s && o.zone == .stack) ∘ markH s t g)) = some o := by
      have e : ((fun o => o.p.id == s && o.zone == .stack) ∘ markH s t g) = (fun o => o.p.id == s && o.zone == .stack) := by
        funext x
        simp [Function.comp_def, (markH_kept s t g x).1, (markH_kept s t g x).2.1]
      rw [e, hf]
    rw [this]; simp [hm]
  unfold moveStackObj; rw [hf1]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, ?_⟩
  intro x hx hxt hxz
  refine ⟨markH s t g x, List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_map_of_mem hx, ?_⟩), ?_, ?_⟩
  · simp [(markH_kept s t g x).1, hxt, hts]
  · exact (markH_kept s t g x).1.trans hxt
  · exact (markH_kept s t g x).2.1.trans hxz

/-- SCHEMA (702.140c, 731.2): merging on top: the merged permanent (the same object t) has the spell's
characteristics, and keeps its own id, controller, damage, counters, tapped status and timestamp -/
theorem merge_on_top (s t : Nat) (g : Game) (x : GO) (hx : x.p.id = t) (hz : x.zone = .battlefield) (sp : SB.Perm)
    (hs : stackRec g s = some sp) :
    topH s t g x = { x with p := mergeP sp x.p, cvo := some (x.cvo.getD x.p) } ∧ (mergeP sp x.p).id = x.p.id ∧ (mergeP sp x.p).ctrl = x.p.ctrl ∧
      (mergeP sp x.p).name = sp.name ∧ (mergeP sp x.p).power = sp.power ∧ (mergeP sp x.p).tough = sp.tough ∧
      (mergeP sp x.p).damage = x.p.damage ∧ (mergeP sp x.p).plus = x.p.plus := by
  refine ⟨by simp [topH, hx, hz, hs], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def mutateExample (subtypes : List Nat) : WG :=
  let creature (id : Nat) : SB.Perm :=
    { id := id, ctrl := 0, tough := 3, damage := 0, dt := false, legend := false, name := id,
      ctype := 2 ^ SB.CT.creature, creatureOrBattle := true }
  let host : GO := { zone := .battlefield, token := false, p := creature 1 }
  let source : GO := { zone := .stack, token := false, p := creature 2 }
  let game : Game :=
    { objs := [host, source]
      fresh := 3
      pls := [{ life := 20, poison := 0, drewEmpty := false, lost := false }]
      tbase := fun _ => ⟨2 ^ SB.CT.creature, true, subtypes⟩ }
  { g := game, stack := [(2, 0)] }


example :
    let initial := mutateExample []
    mutateTargetLegal 19 (fun _ _ => true) initial.g 2 10 = false := by decide

end CR.CovW1c_K14
