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
def attachedAuraSuccessors (before after : Game) (moves : List Event) (host : Nat) : List Nat :=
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
          (moves.findSome? inGraveyard).orElse fun _ => do
            let current ← after.objs.find? (fun o => onBf o && o.p.id == aura.p.id)
            if current.p.aura && current.p.attached == some host &&
                !(SB.dies { view with bf := departed.p :: view.bf } current.p) then
              sbaMoves.findSome? inGraveyard
            else none

theorem attachedAuraSuccessors_no_move (before after : Game) (host : Nat) :
    attachedAuraSuccessors before after [] host = [] := by
  simp [attachedAuraSuccessors]

end CR.ZoneFind
