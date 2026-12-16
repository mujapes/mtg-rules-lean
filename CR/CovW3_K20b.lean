import CR.CovW3_K20
import CR.CovW1b_K06
/-!
# W3c K20: phasing out "until" an event (610.4, 610.4a-c) with the W3c hub's phasing requests

W3c hub: a resolving effect requests phasing (Game.phq: (permanents, out?)), and the loop carries the
requests out right after the effect (GameValidStackP4.phApply, first step of sxoRun): phasing out
(Phasing.phaseOut: directly, with what is attached indirectly, logging phasedOut events) only for
permanents on the battlefield, phasing in only for those phased out directly. "Phase out t until src
leaves the battlefield" = if src is still there: the request, the "until" record (ext 61: the untap
step's phasing does not phase it in, 610.4a) and the second one-shot effect as a delayed trigger on
src leaving (603.7c reference to t); otherwise nothing (610.4b/c, as 610.3a/b).
-/
namespace CR.CovW3_K20b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CovW1b_K06

def untilB (t : Nat) (g : Game) : Game :=
  { g with phq := g.phq ++ [([t], true)], ext := fun x => if x = phUntilTag then g.ext x ++ [[(t : Int)]] else g.ext x }

/-- 610.4: phase out t until src leaves the battlefield -/
def phUntilE (src ctl k t : Nat) : EffI :=
  .look (fun g => CovW1b_K06.onBfId g src) fun b =>
    if b = 1 then .seq (.book (untilB t) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)) (.delay src ctl k ⟨.once, some (t, .phased)⟩ (leavesPat src))
    else .prims 0 []

/-- Request a phase-in only for the still-present phased reference. -/
def phBackE (y : Nat × Nat) : EffI :=
  .look (fun g => ((currentReturnReference g y .phased).map Nat.succ).getD 0) fun
    | 0 => .prims 0 []
    | id + 1 => .book (fun g => { g with phq := g.phq ++ [([id], false)] })
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THEOREM (610.4b, 610.4c): if src has already left the battlefield when the effect would phase t out,
nothing happens -/
theorem until_passed (src ctl k t : Nat) (g : Game) (h : findBf g src = none) : (phUntilE src ctl k t).run g = g := by
  simp [phUntilE, CovW1b_K06.onBfId, h, EffI.run, runPrims]

/-- THEOREM (610.4): otherwise the effect requests t's phasing out, records it as phased out "until",
and creates the second one-shot effect, a delayed trigger of src on src leaving the battlefield that
refers to t -/
theorem until_requests (src ctl k t : Nat) (g : Game) (s : GO) (h : findBf g src = some s) :
    ((phUntilE src ctl k t).run g).phq = g.phq ++ [([t], true)] ∧
    phUntil ((phUntilE src ctl k t).run g) t = true ∧
    ((phUntilE src ctl k t).run g).dnew = g.dnew ++ [DT.mk ctl src k .once (some (t, .phased)) 0 g.cleanups g.evs.length (leavesPat src)] := by
  have hb : CovW1b_K06.onBfId g src = 1 := by simp [CovW1b_K06.onBfId, h]
  simp only [phUntilE, EffI.run, hb, if_true]
  refine ⟨rfl, ?_, rfl⟩
  simp [phUntil, untilB]

/-- Resolve the initial phase-out instruction against the event history
since the spell or activated ability went on the stack or the ability triggered. -/
def phaseOutBeforeEvent (cursor target : Nat) (event : Event → Bool) : EffI :=
  .look (fun g =>
    if cursor ≤ g.evs.length && !(g.evs.drop cursor).any event && (findBf g target).isSome
    then 1 else 0) fun allowed =>
      if allowed = 1 then .book (untilB target) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
      else .prims 0 []

theorem phaseOutBeforeEvent_already_occurred (g : Game) (cursor target : Nat) (event : Event → Bool)
    (happened : (g.evs.drop cursor).any event = true) :
    (phaseOutBeforeEvent cursor target event).run g = g := by
  simp only [phaseOutBeforeEvent, EffI.run, happened, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_ne_one, runPrims, List.foldl_nil]

theorem phaseOutBeforeEvent_requests (g : Game) (cursor target : Nat) (event : Event → Bool)
    (recorded : cursor ≤ g.evs.length) (waiting : (g.evs.drop cursor).any event = false)
    (present : (findBf g target).isSome = true) :
    ((phaseOutBeforeEvent cursor target event).run g).phq = g.phq ++ [([target], true)] ∧
      phUntil ((phaseOutBeforeEvent cursor target event).run g) target = true := by
  have valid : decide (cursor ≤ g.evs.length) = true := decide_eq_true recorded
  simp only [phaseOutBeforeEvent, EffI.run, valid, waiting, present, Bool.not_false,
    Bool.and_self, ite_true]
  simp [untilB, phUntil]

/-- Stage a shared phase-out and its source-departure links. The records
become active only when the corresponding direct phase-out is logged. -/
def phaseOutGroupUntilDeparture (cursor source : Nat) (requested : List Nat) : EffI :=
  .look (fun g => if g.phq.isEmpty && cursor ≤ g.evs.length &&
      !(g.evs.drop cursor).any (leavesPat source)
    then 1 else 0) fun allowed =>
      if allowed = 1 then
        .book (fun g =>
          let targets := requested.eraseDups.filter (fun id => (findBf g id).isSome)
          let links := targets.map fun id =>
            [Int.ofNat id, Int.ofNat source, Int.ofNat (phaseOutCount g id + 1)]
          if targets.isEmpty then g else
            { g with
              phq := [(targets, true)]
              ext := fun tag => if tag = phUntilTag then g.ext tag ++ links else g.ext tag })
          (fun g => by
            dsimp only
            split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
      else .prims 0 []

theorem phaseOutGroupUntilDeparture_too_late (g : Game) (cursor source : Nat)
    (targets : List Nat) (departed : (g.evs.drop cursor).any (leavesPat source) = true) :
    (phaseOutGroupUntilDeparture cursor source targets).run g = g := by
  simp only [phaseOutGroupUntilDeparture, EffI.run, departed, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ite_false, Nat.zero_ne_one, runPrims, List.foldl_nil]

def phaseOutGroupUntilSpellDeparture (spell source : Nat) (targets : List Nat) : EffI :=
  .look (fun g => (spellEntryCursor g spell).getD 0) fun cursor =>
    if cursor = 0 then .prims 0 [] else phaseOutGroupUntilDeparture cursor source targets

def phaseOutBeforeSpellEvent (spell target : Nat) (event : Event → Bool) : EffI :=
  .look (fun g => (spellEntryCursor g spell).getD 0) fun cursor =>
    if cursor = 0 then .prims 0 [] else phaseOutBeforeEvent cursor target event

theorem phaseOutBeforeSpellEvent_at_cursor (g : Game) (spell target cursor : Nat) (event : Event → Bool)
    (found : spellEntryCursor g spell = some (cursor + 1)) :
    (phaseOutBeforeSpellEvent spell target event).run g =
      (phaseOutBeforeEvent (cursor + 1) target event).run g := by
  simp [phaseOutBeforeSpellEvent, EffI.run, found]

/-- THEOREM (610.4, 702.26a): carrying out a phase-out request: a requested permanent on the
battlefield is phased out (the same object, zone .phased) and its phasedOut event is logged -/
theorem request_phases_out (g : Game) (t : Nat) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = t) (hz : o.zone = .battlefield) :
    ∃ o' ∈ (phOne g ([t], true)).objs, o'.p = o.p ∧ o'.zone = .phased ∧ Event.phasedOut t ∈ (phOne g ([t], true)).evs := by
  have hin : g.objs.any (fun x => x.p.id == t && x.zone == .battlefield) = true :=
    List.any_eq_true.mpr ⟨o, ho, by simp [hi, hz]⟩
  have hf : [t].filter (fun i => g.objs.any (fun x => x.p.id == i && x.zone == .battlefield)) = [t] := by simp [hin]
  refine ⟨phz ([t] ++ [t].flatMap (attachedTo g)) .phased o, ?_, phz_p _ _ _, ?_, ?_⟩
  · simp only [phOne, if_true, hf]; exact List.mem_map_of_mem ho
  · unfold phz; rw [if_pos (by simp [hi, hz])]
  · simp only [phOne, if_true, hf]; simp

/-- THEOREM (610.4): the second effect requests the referred permanent's phasing in; carried out, a
permanent phased out directly comes back (it is not taken in otherwise: 610.4a, a permanent that
phased in by another effect is no longer phased out directly) -/
theorem back_requests (y : Nat × Nat) (g : Game) :
    ((phBackE y).run g).phq =
      g.phq ++ (currentReturnReference g y .phased).toList.map (fun id => ([id], false)) := by
  cases ref : currentReturnReference g y .phased <;> simp [phBackE, ref, EffI.run, runPrims]

/-- THEOREM (610.4, 702.26a): the loop carries out a single phasing request right after the effect
(phApply, first step of sxoRun): the objects are those of that request's phasing, the request is
cleared, and nothing but the objects, the phased-out list and the log changes -/
theorem loop_applies (g : Game) (r : List Nat × Bool) (h : g.phq = [r]) :
    (phApply g).objs = (phOne { g with objs := g.objs, out := g.out, evs := g.evs } r).objs ∧ (phApply g).phq = [] ∧
    (phApply g).ext = g.ext ∧ (phApply g).fresh = g.fresh := by
  refine ⟨?_, rfl, rfl, rfl⟩
  show (g.phq.foldl (phStepF g) (g.objs, g.out, g.evs)).1 = _
  rw [h]; rfl

/-- Gather the directly phased-out targets whose source left in this event batch. -/
def departingPhaseTargets (g : Game) (events : List Event) (links : List (Nat × Nat)) : List Nat :=
  (links.filterMap fun (source, target) =>
    if events.any (leavesPat source) && g.out.contains (target, true)
    then some target else none).eraseDups

/-- Queue one phasing request for every eligible target from a shared departure batch.
The caller supplies the links still active at the time of the departure. -/
def returnPhaseBatch (events : Game → List Event) (links : Game → List (Nat × Nat)) : EffI :=
  .book (fun g =>
    let targets := departingPhaseTargets g (events g) (links g)
    if targets.isEmpty then g else { g with phq := g.phq ++ [(targets, false)] })
    (fun g => by
      dsimp only; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem returnPhaseBatch_request (g : Game) (events : List Event) (links : List (Nat × Nat))
    (nonempty : (departingPhaseTargets g events links).isEmpty = false) :
    ((returnPhaseBatch (fun _ => events) (fun _ => links)).run g).phq =
      g.phq ++ [(departingPhaseTargets g events links, false)] := by
  simp only [returnPhaseBatch, EffI.run, nonempty, Bool.false_eq_true, if_false]

theorem returnPhaseBatch_applies (g : Game) (events : List Event) (links : List (Nat × Nat))
    (noPending : g.phq = [])
    (nonempty : (departingPhaseTargets g events links).isEmpty = false) :
    let after := phApply ((returnPhaseBatch (fun _ => events) (fun _ => links)).run g)
    after.objs = (phOne g (departingPhaseTargets g events links, false)).objs ∧
      after.phq = [] := by
  let queued := (returnPhaseBatch (fun _ => events) (fun _ => links)).run g
  have pending : queued.phq = [(departingPhaseTargets g events links, false)] := by
    rw [returnPhaseBatch_request g events links nonempty, noPending, List.nil_append]
  have objs : queued.objs = g.objs := by
    simp only [queued, returnPhaseBatch, EffI.run, nonempty, Bool.false_eq_true, if_false]
  have out : queued.out = g.out := by
    simp only [queued, returnPhaseBatch, EffI.run, nonempty, Bool.false_eq_true, if_false]
  obtain ⟨applied, cleared, _, _⟩ := loop_applies queued _ pending
  refine ⟨?_, cleared⟩
  rw [applied]
  simp only [phOne, Bool.false_eq_true, if_false, phaseIn, objs, out]
  have attachments : attachedOut queued = attachedOut g := by
    funext id
    simp only [attachedOut, objs]
  rw [attachments]

#guard
  let card (id : Nat) : GO :=
    let p : SB.Perm :=
      { id := id, ctrl := 0, name := 0, tough := 1, damage := 0, dt := false, legend := false }
    { zone := .phased, p := p }
  let events := [.zone 1 7 .battlefield .graveyard, .zone 2 8 .battlefield .exile]
  let g : Game :=
    { objs := [card 3, card 4, card 5, card 6], pls := [], fresh := 9,
      out := [(3, true), (4, true), (5, true), (6, false)], evs := events }
  let queued := (returnPhaseBatch (fun _ => events) (fun _ => [(1, 3), (2, 4), (1, 3), (9, 5), (2, 6)])).run g
  let returned := phApply queued
  queued.phq == [([3, 4], false)] &&
    returned.objs.map (·.zone) == [.battlefield, .battlefield, .phased, .phased] &&
    returned.out == [(5, true), (6, false)] && returned.evs == g.evs

/-- A link retains the count of phase-out events for this target when
its initiating phase-out was applied. A later phase-out invalidates it. -/
structure PhaseDepartureLink where
  source : Nat
  target : Nat
  outEvents : Nat

/-- Capture only targets actually phased out directly by this operation. -/
def capturePhaseDeparture (before after : Game) (source target : Nat) : Option PhaseDepartureLink :=
  let count := phaseOutCount after target
  if !before.out.contains (target, true) && after.out.contains (target, true) &&
      phaseOutCount before target < count
  then some ⟨source, target, count⟩ else none

def PhaseDepartureLink.active (link : PhaseDepartureLink) (g : Game) : Bool :=
  g.out.contains (link.target, true) && phaseOutCount g link.target == link.outEvents

theorem PhaseDepartureLink.inactive_after_later_out (link : PhaseDepartureLink) (g : Game)
    (later : link.outEvents < phaseOutCount g link.target) : link.active g = false := by
  simp [active, Nat.ne_of_gt later]

def activeDepartureLinks (g : Game) (links : List PhaseDepartureLink) : List (Nat × Nat) :=
  links.filterMap (fun link => if link.active g then some (link.source, link.target) else none)

/-- Resolve a single configured departure operation and take its fresh zone events.
The ordinary resolution boundary then applies the one batch of return requests. -/
def withDeparturePhaseReturns (departure : EffI) (links : List PhaseDepartureLink) : EffI :=
  .look (fun g => g.evs.length) fun start =>
    .seq departure (returnPhaseBatch (fun g => g.evs.drop start) (fun g => activeDepartureLinks g links))

theorem withDeparturePhaseReturns_request (g : Game) (departure : EffI)
    (links : List PhaseDepartureLink)
    (nonempty : (departingPhaseTargets (departure.run g)
      ((departure.run g).evs.drop g.evs.length) (activeDepartureLinks (departure.run g) links)).isEmpty = false) :
    ((withDeparturePhaseReturns departure links).run g).phq =
      (departure.run g).phq ++ [(departingPhaseTargets (departure.run g)
        ((departure.run g).evs.drop g.evs.length) (activeDepartureLinks (departure.run g) links), false)] := by
  simp only [withDeparturePhaseReturns, returnPhaseBatch, EffI.run, nonempty,
    Bool.false_eq_true, if_false]

#guard
  let card (id : Nat) (zone : Zone) : GO :=
    let p : SB.Perm :=
      { id := id, ctrl := 0, name := 0, tough := 1, damage := 0, dt := false, legend := false }
    { zone := zone, p := p }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [card 1 .battlefield, card 3 .phased, card 4 .phased, card 5 .phased],
      pls := [player], fresh := 9, out := [(3, true), (4, true), (5, true)],
      evs := [.phasedOut 3, .phasedOut 4, .phasedOut 5, .phasedOut 5, .zone 2 8 .battlefield .exile] }
  let effect := withDeparturePhaseReturns (.leave 1 .exile)
    [⟨1, 3, 1⟩, ⟨1, 4, 1⟩, ⟨2, 5, 2⟩, ⟨1, 5, 1⟩]
  let queued := (ReplGame.replT effect).run g
  let returned := phApply queued
  queued.phq == [([3, 4], false)] &&
    (objById returned 9).any (·.zone == .exile) && returned.out == [(5, true)]

#guard
  let p : SB.Perm :=
    { id := 3, ctrl := 0, name := 0, tough := 1, damage := 0, dt := false, legend := false }
  let before : Game := { objs := [{ zone := .battlefield, p := p }], pls := [], fresh := 4 }
  let firstOut := phOne before ([3], true)
  let cameIn := phOne firstOut ([3], false)
  let secondOut := phOne cameIn ([3], true)
  (capturePhaseDeparture before firstOut 1 3).any (fun link =>
    link.active firstOut && !link.active cameIn && !link.active secondOut)

#guard
  let p : SB.Perm :=
    { id := 3, ctrl := 0, name := 0, tough := 1, damage := 0, dt := false, legend := false }
  let event := Event.zone 1 2 .battlefield .exile
  let g : Game := { objs := [{ zone := .battlefield, p := p }], pls := [], fresh := 4, evs := [event] }
  let missed := (ReplGame.replT (phaseOutBeforeEvent 0 3 (leavesPat 1))).run g
  let queued := (ReplGame.replT (phaseOutBeforeEvent 1 3 (leavesPat 1))).run g
  missed.phq.isEmpty && (objById missed 3).any (fun o => o.zone == .battlefield) &&
    (phApply queued).out.contains (3, true) && phUntil (phApply queued) 3

#guard
  let p : SB.Perm :=
    { id := 3, ctrl := 0, name := 0, tough := 1, damage := 0, dt := false, legend := false }
  let stackEntry := Event.zone 4 5 .hand .stack
  let departure := Event.zone 1 2 .battlefield .exile
  let castDone := Event.cast 5 4 0
  let base : Game := { objs := [{ zone := .battlefield, p := p }], pls := [], fresh := 6 }
  let after := { base with evs := [stackEntry, departure, castDone] }
  let before := { base with evs := [departure, stackEntry, castDone] }
  let effect := ReplGame.replT (phaseOutBeforeSpellEvent 5 3 (leavesPat 1))
  (effect.run after).phq.isEmpty && (phApply (effect.run before)).out.contains (3, true)

#guard
  let p (id : Nat) : SB.Perm :=
    { id := id, ctrl := 0, name := 0, tough := 2, damage := 0, dt := false, legend := false }
  let pl : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .battlefield, p := p 1 }, { zone := .battlefield, p := p 2 },
      { zone := .battlefield, p := p 3 }], pls := [pl], fresh := 8,
      evs := [.zone 6 7 .hand .stack] }
  let effect := ReplGame.replT (phaseOutGroupUntilSpellDeparture 7 1 [2, 3])
  let out := phApply (effect.run g)
  let unscheduled := phOne (phOne out ([3], false)) ([3], true)
  let queued := (ReplGame.replT (.leave 1 .graveyard)).run out
  let stale := (ReplGame.replT (.leave 1 .graveyard)).run unscheduled
  let returned := phApply queued
  phUntil out 2 && phUntil out 3 && !phUntil unscheduled 3 &&
    queued.phq == [([2, 3], false)] && stale.phq == [([2], false)] &&
    (objById returned 2).any (fun o => o.zone == .battlefield) &&
    (objById returned 3).any (fun o => o.zone == .battlefield) &&
    (returned.ext phUntilTag).isEmpty

end CR.CovW3_K20b
