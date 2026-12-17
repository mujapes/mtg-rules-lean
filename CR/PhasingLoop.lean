import CR.GameValidAllP1
/-!
# 702.26 phasing as a step of the loop; 603.2d/603.2h at step begins (R31, GAPS 318, 332)

R31 hub (GameValidAllP1): entering the untap step the loop runs `phUntap`: the phasing event of
702.26a (Phasing.phaseEvent: simultaneous; permanents with phasing (layer-6 bit `phBit`, read through
kw6) that the active player controls phase out, their Auras/Equipment/Fortifications indirectly
(702.26g/h); those that phased out directly under that player phase in with what phased out with them)
and then the untap of 502.3, which skips phased-out permanents (702.26b). Every permanent that phases
out is logged as a `phasedOut` event (603.10b) and handed to the step-begin trigger collection
(`begT ... more`). The step-begin collection (and delayed triggers firing then) now goes through the
Rules' extra-trigger effects and "only once each turn" ledger (`multT`, 603.2d/603.2h).

Theorems:
* phStep_objs_eq: 702.26d phasing changes no object identity or characteristics (only the phased-out status, R32), no zone event
* phStep_evs: 603.10b one phasedOut event per permanent phasing out, in order
* going_out: 702.26a a phased-in permanent with phasing the active player controls is phased out after
* attached_out: 702.26g what is attached to it is phased out too
* out_stays_tapped: 702.26b a phased-out permanent is not untapped
* in_untaps: 502.3 a phased-in permanent of the active player without a stun counter is untapped
* entW_untap: the loop's untap step collects triggers on the begin event AND the phasedOut events
* entW_other: other steps hand no phasing events (W3: the precombat main phase hands the lore events of 505.4, loreEvs)
* begT_more_rules: 603.2d/h apply at step begins; begT_once_blocks: an "only once each turn"
  triggered ability whose action was taken this turn does not trigger at a step begin either
-/
namespace CR.PhasingLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem phStep_objs_eq (ap : Nat) (g : Game) : (phStep ap g).objs.map (·.p) = g.objs.map (·.p) := (phStep_objs ap g).1

/-- THEOREM (603.10b, 702.26d): the phasing event logs exactly the phasedOut events, no zone event -/
theorem phStep_evs (ap : Nat) (g : Game) : (phStep ap g).evs = g.evs ++ (phOutIds g ap).map Event.phasedOut := rfl

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let body : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 2, damage := 0, dt := false,
      legend := false, kw := 2 ^ phBit }
  let g : Game := { objs := [{ zone := .battlefield, p := body }], pls := [player, player], fresh := 2 }
  let grant : KE :=
    { id := 1
      e := ⟨.ability, 1, 0, 0, id⟩
      p := fun abilities => abilities ++ [(KwSector.kwSpaceSculptor, 0)] }
  let given := { g with kweffs := [grant] }
  let phased := preparedPhasing { given with phq := [([1], true)] }
  let untap := phStep 0 given
  (objById phased 1).any (fun o => o.zone == .phased) &&
    (objById untap 1).any (fun o => o.zone == .phased) &&
    sectorAbility { phased with kweffs := [] } (1, 1) &&
    sectorAbility { untap with kweffs := [] } (1, 1)

/-- 702.26g: the indirectly phasing attachments, and the directly phasing permanents (702.26h) -/
def indL (g : Game) (ap : Nat) : List Nat := (goingOut (hasPh g) g ap).flatMap (attachedTo (phaseIn g (comingIn g ap)))
def dirL (g : Game) (ap : Nat) : List Nat := (goingOut (hasPh g) g ap).filter (fun i => !(indL g ap).contains i)

theorem phStep_out (ap : Nat) (g : Game) :
    (phStep ap g).out = (phaseIn g (comingIn g ap)).out ++ (dirL g ap).map (·, true) ++ (indL g ap).map (·, false) := rfl

/-- THEOREM (702.26a): a phased-in permanent with phasing that the active player controls is
phased out after the untap step's phasing event (directly or, 702.26h, indirectly) -/
theorem going_out (ap : Nat) (g : Game) (i : Nat) (hi : i ∈ goingOut (hasPh g) g ap) : isOut (phStep ap g) i = true := by
  unfold isOut; rw [phStep_out]
  by_cases hc : (indL g ap).contains i = true
  · exact List.any_eq_true.mpr ⟨(i, false), by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨i, List.contains_iff_mem.mp hc, rfl⟩, by simp⟩
  · exact List.any_eq_true.mpr ⟨(i, true), by
      simp only [List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inl (Or.inr ⟨i, by unfold dirL; exact List.mem_filter.mpr ⟨hi, by simpa using hc⟩, rfl⟩), by simp⟩

/-- THEOREM (702.26g): what is attached to such a permanent phases out with it (indirectly) -/
theorem attached_out (ap : Nat) (g : Game) (i a : Nat) (hi : i ∈ goingOut (hasPh g) g ap)
    (ha : a ∈ attachedTo (phaseIn g (comingIn g ap)) i) : isOut (phStep ap g) a = true := by
  unfold isOut; rw [phStep_out]
  have : a ∈ indL g ap :=
    List.mem_flatMap.mpr ⟨i, hi, ha⟩
  exact List.any_eq_true.mpr ⟨(a, false), by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨a, this, rfl⟩, by simp⟩

/-- THEOREM (702.26b): a phased-out permanent is not untapped by the untap step (it is the same object) -/
theorem out_stays_tapped (ap : Nat) (g : Game) (o : GO) (ho : isOut (phStep ap g) o.p.id = true) :
    untapIn (phStep ap g) ap o = o := by
  simp [untapIn, ho]

/-- THEOREM (502.3): a phased-in permanent of the active player without a stun counter, whose untap the one
step does not replace by nothing (R8 701.26a: "doesn't untap" rows), is untapped -/
theorem in_untaps (ap : Nat) (g : Game) (o : GO) (ho : isOut (phStep ap g) o.p.id = false)
    (hb : onBf o = true) (hc : seatAllowed (phStep ap g) ap o.p.ctrl = true) (hs : o.p.ctrs.contains SB.CK.stun = false)
    (hr : (ReplGame.replG (phStep ap g) (.tap o.p.id false)).isNone = false)
    (free : exertActive (phStep ap g) ap o.p.id = false)
    (untap : declineUntap (phStep ap g) o = false) :
    (untapIn (phStep ap g) ap o).p.tapped = false := by
  simpa [untapIn, ho, hr, hc, free, untap] using ap_untapped o.p.ctrl o hb rfl hs

theorem declined_untap_keeps_tapped (g : Game) (active : Nat) (o : GO)
    (onField : onBf o = true) (declined : declineUntap g o = true) :
    (untapIn g active o).p.tapped = o.p.tapped := by
  unfold untapIn
  split
  · rfl
  · simp [onField, declined, SB.Perm.clrF]

private def optionalUntapExample : Game :=
  let artifact (id : Nat) : SB.Perm :=
    { id := id, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false,
      name := id, tapped := true }
  { objs := [{ zone := .battlefield, p := artifact 1 }, { zone := .battlefield, p := artifact 2 }]
    pls := [], fresh := 3
    picks := fun _ => 1
    ext := fun tag => if tag = optionalUntapTag then [[-1, 1]] else [] }

example :
    optionalUntapExample.objs.map (fun o => (o.p.id, (untapIn optionalUntapExample 0 o).p.tapped)) =
      [(1, true), (2, false)] := by decide

example :
    let X : RCtx := { dnFlipL := fun _ g =>
      if (findBf g 2).any (fun o => o.p.tapped) then [2] else [] }
    let initial := { optionalUntapExample with
      objs := (optionalUntapExample.objs.filter (·.p.id == 2)).map (fun o => { o with zone := .phased })
      out := [(2, true)] }
    let game := enterPDN X ⟨1, 0, .untap⟩ initial
    game.tback.any (·.1 == 2) = true := by
  simp [enterPDN, untapPermanents, dnEnter, dnTf, phasePrepare, PrepareOne.ensureCopy,
    PrepareOne.preparedPermanent, PrepareOne.sourceOf, GO.prepareSource, PrepareOne.designation,
    Option.filter, phStep, phEnd, phaseEvent, phaseIn, phaseOut,
    goingOut, comingIn, optionalUntapExample, phaseReturnDue, phaseReturnSeat, phUntil, phUntilTag,
    findBf, onBf, phz, attachedOut, faceTurnPermitted, downNow, faceTurnForbidden, faceTurnRestrictionTag, isMeldObject, Lay.meld, flipT]

/-- the untap step of the loop: phasing, then the untap of the phased-in permanents -/
theorem phUntap_objs (ap : Nat) (g : Game) : (phUntap ap g).objs = (phStep ap g).objs.map (untapIn (phStep ap g) ap) := rfl

/-- THEOREM (603.10b, 702.26a): entering the untap step, triggers are collected on the begin event
and on the phasedOut events of the phasing event -/
theorem entW_untap (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .untap) :
    entW R X p s = queueStateTriggers (begT R.abil p (entW0 R X p s) R.tmore R.tonce
      ((phOutIds s.g p.active).map Event.phasedOut ++ entryFaceTurnEvents p s.g (entW0 R X p s).g)) := by
  simp [entW, phEvs, loreEvs, stepTbaEvents, h]

theorem entW_other (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step ≠ .untap) :
    entW R X p s = queueStateTriggers (begT R.abil p (entW0 R X p s) R.tmore R.tonce (loreEvs p s.g ++ stepTbaEvents R X p s.g)) := by
  simp [entW, phEvs, entryFaceTurnEvents, h]

/-- THEOREM (603.2d/603.2h at a step begin): the new waiting instances are the begin-event (and
delayed) triggers run through the Rules' multipliers and once-each-turn ledger -/
theorem begT_more_rules (abil p) (s : WG) (fx once mo) :
    (begT abil p s fx once mo).pend = s.pend ++ multT fx once s.g
      (collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo) ++
       (s.dels.filter (DT.alive s.g)).flatMap (fun d => dfire d (Event.begin (stepCode p.step) p.active :: mo))) := rfl

/-- THEOREM (603.2h): an "only once each turn" instance whose action its controller took this turn
does not trigger at a step begin (begin-event or delayed) -/
theorem begT_once_blocks (abil p) (s : WG) (fx once mo) (w : Waiting (Nat × Nat))
    (ho : once w.ab = true) (hd : tdoneG s.g w.ctrl w.ab = true) (hn : w ∉ s.pend) :
    w ∉ (begT abil p s fx once mo).pend := by
  rw [begT_more_rules]; intro h
  rcases List.mem_append.mp h with h | h
  · exact hn h
  · exact TrigMulti.onceT_blocks once (tdoneG s.g) _ w ho hd (TrigMulti.more_sub _ _ w h)

/-- 603.2d: with no extra-trigger effect and no once-each-turn ability the collection is the plain one -/
theorem begT_plain (abil p) (s : WG) (mo) :
    (begT abil p s (fun _ => []) (fun _ => false) mo).pend = s.pend ++
      (collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo) ++
       (s.dels.filter (DT.alive s.g)).flatMap (fun d => dfire d (Event.begin (stepCode p.step) p.active :: mo))) := by
  rw [begT_more_rules, multT_none]

end CR.PhasingLoop

namespace CR.PhasingLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (R8, 701.26a / 614.17 on the untap step): a permanent whose untap the one step replaces by nothing
stays as it is -/
theorem untap_replaced (ap : Nat) (g : Game) (o : GO) (hr : ReplGame.replG (phStep ap g) (.tap o.p.id false) = none) :
    untapIn (phStep ap g) ap o = o := by
  simp [untapIn, hr]

#guard
  let body : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 10,
      des := [PrepareOne.designation] }
  let inset := { body with name := 11, des := [] }
  let source : GO := { zone := .phased, p := body, lay := Lay.prepare, alt := [inset] }
  let initial : Game := { objs := [source], out := [(1, true)], fresh := 2, pls := [] }
  let untap := enterPDN {} ⟨1, 0, .untap⟩
  let returned := untap initial
  let following := untap returned
  (findBf returned 1).isSome && returned.fresh == 3 && following.fresh == 3 &&
    (objById returned 2).any (fun o => o.prepareSource == some 1 && o.p.name == 11)

#guard
  let body : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 10,
      des := [PrepareOne.designation] }
  let inset := { body with name := 11, des := [] }
  let source : GO := { zone := .battlefield, p := body, lay := Lay.prepare, alt := [inset] }
  let board : Game := { objs := [source], fresh := 2, pls := [] }
  let prepared := PrepareOne.ensureCopy prepareSpellProfile board 1
  let resolved := sxoRun { g := { prepared with phq := [([1], true), ([1], false)] } }
  (findBf resolved.g 1).isSome && resolved.g.fresh == 4 &&
    (objById resolved.g 2).isNone &&
    (objById resolved.g 3).any (fun o => o.prepareSource == some 1 && o.p.name == 11)

end CR.PhasingLoop
