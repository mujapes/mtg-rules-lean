import CR.Zones4
import CR.GameMain
/-!
# 400.7 exceptions: finding the new object

400.7 makes a moved object a new object. 400.7h-j: other parts of the effect that moved it can
still find it. In the loop that is `EffI.bind e k`: `k` receives the id the moved card gets.
-/
namespace CR.ZoneFind
open CR CR.Gm CR.GameValid CR.GameMain

/-- 400.7j: when "move card t to zone z" moves something, the new object is in zone z with the
fresh id -/
theorem move_finds_new (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) (hzo : z ≠ .outside)
    (hx : ∃ x ∈ g.objs, (fun o => o.zone != .stack && (canMoveCardIn g z o && o.p.id == t)) x = true) :
    ∃ y ∈ ((EffI.move t z).run g).objs, y.p.id = g.fresh ∧ y.zone = z := by
  obtain ⟨r, hr, y, hy, hyi, hyz⟩ := firstTo_hit _ z g.fresh g.objs hx
  simp only [EffI.run, if_neg (show ¬(z = Zone.stack ∨ z = Zone.outside) from fun e => e.elim hz hzo), moveFirst, hr]
  rcases entZ_cases z g (finishFirstMove g z r) with e | e <;> rw [e]
  · exact ⟨y, hy, hyi, hyz⟩
  · exact ⟨entFix _ y, List.mem_map_of_mem hy, by simpa using hyi, by simpa using hyz⟩

/-- 400.8 and 400.10: resolving the same-zone instruction gives the
card a fresh identity. The two zones recorded on its move are equal. -/
theorem move_within_zone (g : Game) (o : GO) (valid : Valid12 g) (present : o ∈ g.objs)
    (allowedZone : o.zone = .exile ∨ o.zone = .command)
    (eligible : canMoveCardIn g o.zone o = true) :
    let moved := (EffI.move o.p.id o.zone).run g
    moved.evs = g.evs ++ [.zone o.p.id g.fresh o.zone o.zone] ∧
      ∃ new ∈ moved.objs, new.zone = o.zone ∧ new.p.id = g.fresh ∧ new.p.id ≠ o.p.id := by
  have notStack : o.zone ≠ .stack := by rcases allowedZone with h | h <;> simp [h]
  have notOutside : o.zone ≠ .outside := by rcases allowedZone with h | h <;> simp [h]
  have notBattlefield : o.zone ≠ .battlefield := by rcases allowedZone with h | h <;> simp [h]
  let query := fun card : GO => card.zone != .stack && (canMoveCardIn g o.zone card && card.p.id == o.p.id)
  have subject : ∃ card ∈ g.objs, query card = true := ⟨o, present, by simp [query, notStack, eligible]⟩
  obtain ⟨result, hit, _, _, _, _⟩ := firstTo_hit query o.zone g.fresh g.objs subject
  obtain ⟨original, originalMem, selected, log⟩ := Zones4.firstTo_event query o.zone g.fresh g.objs result hit
  have originalId : original.p.id = o.p.id := by
    simp only [query, Bool.and_eq_true, beq_iff_eq] at selected
    exact selected.2.2
  have identical := GameLeaveAll.nodup_same g.objs valid.2 original originalMem o present originalId
  obtain ⟨new, newMem, id, zone⟩ := move_finds_new g o.p.id o.zone notStack notOutside subject
  refine ⟨?_, new, newMem, zone, id, ?_⟩
  · simp only [EffI.run, if_neg (show ¬(o.zone = .stack ∨ o.zone = .outside) from fun h => h.elim notStack notOutside), entZ_other _ _ _ notBattlefield,
      StickerClock.renewMoved, moveFirst, query, hit, finishFirstMove_evs]
    simp [log, identical]
  · rw [id]
    exact (Nat.ne_of_lt (valid.1 o present)).symm

/-- 400.7j: the rest of the effect ("that card") is run with exactly that new id -/
theorem bind_gets_new (e : EffI) (k : Nat → EffI) (g : Game) :
    (EffI.bind e k).run g = (k g.fresh).run (e.run g) := rfl

/-- A snapshot taken after giving a player permission to cast the card.
Only events from this point on can identify the resulting spell. -/
structure CastContinuation where
  player : Nat
  card : Nat
  start : Nat

def captureCast (g : Game) (player card : Nat) : Option CastContinuation :=
  if freeFor g player card || lastFor g player card then some ⟨player, card, g.evs.length⟩
  else none

/-- A successful cast records both the card's stack move and the completion
event naming the player who cast it. -/
def castSuccessor (events : List Event) (player card : Nat) : Event → Option Nat
  | .zone old spell _ .stack =>
    if old == card && events.any (fun e => match e with
      | .cast id _ caster => id == spell && caster == player
      | _ => false) then some spell
    else none
  | _ => none

def permittedSpell (g : Game) (captured : CastContinuation) : Option Nat :=
  let events := g.evs.drop captured.start
  events.findSome? (castSuccessor events captured.player captured.card)

def withPermittedSpell (captured : CastContinuation) (next : Nat → EffI) : EffI :=
  .look (fun g => ((permittedSpell g captured).map Nat.succ).getD 0) fun
    | 0 => .prims 0 []
    | spell + 1 => next spell

theorem withPermittedSpell_found (g : Game) (captured : CastContinuation) (next : Nat → EffI)
    (spell : Nat) (found : permittedSpell g captured = some spell) :
    (withPermittedSpell captured next).run g = (next spell).run g := by
  simp [withPermittedSpell, EffI.run, found]

theorem withPermittedSpell_absent (g : Game) (captured : CastContinuation) (next : Nat → EffI)
    (missing : permittedSpell g captured = none) :
    (withPermittedSpell captured next).run g = g := by
  simp [withPermittedSpell, EffI.run, runPrims, missing]

/-- 400.7e: a trigger about a zone change can record the new
object as its subject when the destination is public. -/
def publicMoveSubject (origin destination : Zone) (matchesOld : Nat → Bool) : Event → Option Nat
  | .zone old fresh source target =>
    if matchesOld old && source == origin && target == destination && publicZ target then some fresh else none
  | _ => none

theorem publicMoveSubject_found (origin destination : Zone) (matchesOld : Nat → Bool) (old fresh : Nat)
    (matched : matchesOld old = true) (visible : publicZ destination = true) :
    publicMoveSubject origin destination matchesOld (.zone old fresh origin destination) = some fresh := by
  simp [publicMoveSubject, matched, visible]

theorem publicMoveSubject_hidden (origin destination : Zone) (matchesOld : Nat → Bool) (old fresh : Nat)
    (hidden : publicZ destination = false) :
    publicMoveSubject origin destination matchesOld (.zone old fresh origin destination) = none := by
  simp [publicMoveSubject, hidden]

def movedSubjectPresent (destination : Zone) (key : Nat × Nat) (g : Game) : Bool :=
  publicZ destination && g.objs.any (fun o => o.p.id == ktX key && o.zone == destination)

/-- The reader uses the recorded post-move ID. If that object has since
left its public destination, the dependent instruction is skipped. -/
def withPublicMoveSubject (destination : Zone) (key : Nat × Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => if movedSubjectPresent destination key g then 1 else 0) fun found =>
    if found = 1 then effect (ktX key) else .prims 0 []

theorem withPublicMoveSubject_run (destination : Zone) (key : Nat × Nat) (effect : Nat → EffI)
    (g : Game) (present : movedSubjectPresent destination key g = true) :
    (withPublicMoveSubject destination key effect).run g = (effect (ktX key)).run g := by
  simp [withPublicMoveSubject, EffI.run, present]

/-- The battlefield snapshot identifies the Auras that enchanted the
departing permanent. Match them against that batch and the first SBA round. -/
def attachedAuraMoves (before after : Game) (moves : List Event) (host : Nat) : List (Nat × Nat) :=
  if !(moves.any fun
      | .zone old _ .battlefield target => old == host && target != .battlefield
      | _ => false) then []
  else
    match before.objs.find? (fun o => onBf o && o.p.id == host) with
    | none => []
    | some departed =>
      let next := step after
      let sbaMoves := next.sevs.drop after.sevs.length
      let view := bfView after
      before.objs.filterMap fun aura => do
        if !(onBf aura && aura.p.aura && aura.p.attached == some host) then none
        else
          let inGraveyard := publicMoveSubject .battlefield .graveyard (· == aura.p.id)
          let successor ← (moves.findSome? inGraveyard).orElse fun _ => do
            let current ← after.objs.find? (fun o => onBf o && o.p.id == aura.p.id)
            if current.p.aura && current.p.attached == some host &&
                !(SB.dies { view with bf := departed.p :: view.bf } current.p) then
              sbaMoves.findSome? inGraveyard
            else none
          some (aura.p.id, successor)

def attachedAuraSuccessors (before after : Game) (moves : List Event) (host : Nat) : List Nat :=
  (attachedAuraMoves before after moves host).map Prod.snd

theorem attachedAuraSuccessors_no_move (before after : Game) (host : Nat) :
    attachedAuraSuccessors before after [] host = [] := by
  simp [attachedAuraSuccessors, attachedAuraMoves]

/-! ## 603.6e Aura-departure continuations -/

structure AuraDeparture where
  permanent : Option (Nat × Zone)
  aura : Option Nat
deriving DecidableEq

/-- Capture the successors of both objects for an already-matched
Aura trigger. The host's successor is usable only in a public zone. -/
def captureAuraDeparture (before after : Game) (moves : List Event) (aura host : Nat) : AuraDeparture :=
  { permanent := moves.findSome? fun
      | .zone old new .battlefield zone =>
        if old == host && zone != .battlefield && publicZ zone then some (new, zone) else none
      | _ => none
    aura := (attachedAuraMoves before after moves host).lookup aura }

def auraDepartureSubjects (g : Game) (captured : AuraDeparture) : Option Nat × Option Nat :=
  (captured.permanent.bind fun (id, zone) =>
    if (objById g id).any (·.zone == zone) then some id else none,
   captured.aura.filter fun id => (objById g id).any (·.zone == .graveyard))

/-- Use the recorded subjects independently. Moving either one again
ends its reference without invalidating the other. -/
def withAuraDepartureSubjects (captured : AuraDeparture) (effect : Option Nat → Option Nat → EffI) : EffI :=
  ReplGame.lookL (fun g =>
    let (permanent, aura) := auraDepartureSubjects g captured
    [(permanent.map Nat.succ).getD 0, (aura.map Nat.succ).getD 0]) fun
      | [permanent, aura] => effect (if permanent = 0 then none else some (permanent - 1))
          (if aura = 0 then none else some (aura - 1))
      | _ => .prims 0 []

theorem withAuraDepartureSubjects_run (g : Game) (captured : AuraDeparture)
    (effect : Option Nat → Option Nat → EffI) :
    (withAuraDepartureSubjects captured effect).run g =
      (effect (auraDepartureSubjects g captured).1 (auraDepartureSubjects g captured).2).run g := by
  simp only [withAuraDepartureSubjects, ReplGame.lookL_run]
  cases (auraDepartureSubjects g captured).1 <;> cases (auraDepartureSubjects g captured).2 <;> rfl

private def auraDepartureExample : Game :=
  let host : SB.Perm :=
    { id := 1, name := 1, ctrl := 0, tough := 3, damage := 0, dt := false, legend := false,
      ctype := 2 ^ SB.CT.creature, creatureOrBattle := true }
  let aura :=
    { host with
      id := 2, name := 2, ctype := 2 ^ SB.CT.enchantment, creatureOrBattle := false,
      aura := true, attached := some 1 }
  { objs := [{ zone := .battlefield, p := host }, { zone := .battlefield, p := aura }],
    pls := [], fresh := 3 }

#guard
  let before := auraDepartureExample
  let after := moveBf before 1 .exile
  let captured := captureAuraDeparture before after (after.evs.drop before.evs.length) 2 1
  let settled := step after
  auraDepartureSubjects settled captured == (some 3, some 4) &&
    auraDepartureSubjects ((EffI.move 3 .hand).run settled) captured == (none, some 4)

/-- Find the object a declined madness cast moved from exile. The trigger
supplies the discarded card's exile identity and its own resolution events. -/
def madnessPublicSuccessor (g : Game) (exiled : Nat) (resolution : List Event) : Option Nat :=
  match resolution.findSome? (fun event =>
    match event with
    | .zone old fresh .exile target =>
      if old == exiled then some (fresh, target) else none
    | _ => none) with
  | some (fresh, target) =>
    if target != .stack && publicZ target &&
        (objById g fresh).any (fun o => o.zone == target)
    then some fresh else none
  | none => none

/-- Run a dependent instruction only if the recorded public successor still exists. -/
def withMadnessPublicSuccessor (exiled : Nat) (resolution : List Event) (effect : Nat → EffI) : EffI :=
  .look (fun g => ((madnessPublicSuccessor g exiled resolution).map Nat.succ).getD 0)
    (fun id => match id with
      | 0 => .prims 0 []
      | id + 1 => effect id)

theorem withMadnessPublicSuccessor_run (g : Game) (exiled : Nat) (resolution : List Event)
    (effect : Nat → EffI) :
    (withMadnessPublicSuccessor exiled resolution effect).run g =
      match madnessPublicSuccessor g exiled resolution with
      | none => g
      | some id => (effect id).run g := by
  cases h : madnessPublicSuccessor g exiled resolution <;>
    simp [withMadnessPublicSuccessor, EffI.run, runPrims, h]

theorem madnessPublicSuccessor_found (g : Game) (exiled fresh : Nat) (target : Zone)
    (notCast : target ≠ .stack) (visible : publicZ target = true)
    (present : (objById g fresh).any (fun o => o.zone == target) = true) :
    madnessPublicSuccessor g exiled [.zone exiled fresh .exile target] = some fresh := by
  simp [madnessPublicSuccessor, notCast, visible, present]

theorem madnessPublicSuccessor_cast (g : Game) (exiled fresh : Nat) :
    madnessPublicSuccessor g exiled [.zone exiled fresh .exile .stack] = none := by
  simp [madnessPublicSuccessor]

#guard
  let exiled : SB.Perm :=
    { id := 1, name := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false }
  let g : Game := { objs := [{ zone := .exile, p := exiled }], pls := [], fresh := 2 }
  let returned := (ReplGame.replT (.move 1 .graveyard)).run g
  let events := returned.evs.drop g.evs.length
  let hidden := (ReplGame.replT (.move 1 .hand)).run g
  let follow := ReplGame.replT (withMadnessPublicSuccessor 1 events (fun id => .move id .exile))
  madnessPublicSuccessor returned 1 events == some 2 &&
    (objById (follow.run returned) 3).any (fun o => o.zone == .exile) &&
    (madnessPublicSuccessor hidden 1 (hidden.evs.drop g.evs.length)).isNone &&
    (madnessPublicSuccessor ((EffI.move 2 .exile).run returned) 1 events).isNone

end CR.ZoneFind
