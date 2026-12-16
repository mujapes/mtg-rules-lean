import CR.GameValidAllP4
import CR.NthResolutionTrigger
import CR.KwVisitLoop

/-! # Surge and warp in the current turn's cast history -/

namespace CR.TurnCastKeywords
open CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

/-- The proposed spell has not generated its cast event yet. Thus any
qualifying cast in the current turn is another spell. -/
def teamCastThisTurn (g : Game) (caster : Nat) : Bool :=
  (g.evs.drop (NthResolutionTrigger.firstTurnEvent g)).any fun
    | .cast _ _ player => teamOf g player == teamOf g caster
    | _ => false

/-- The marked alternative costs use the ordinary cast proposal path,
with the additional team cast condition for surge. -/
def withSurgeCosts (R : Rules) (surge : Nat → Nat → Bool) : Rules :=
  { R with altOK := fun g player name option =>
      R.altOK g player name option && (!surge name option || teamCastThisTurn g player) }

theorem teammate_cast_enables_surge (g : Game) (caster teammate spell name : Nat)
    (recent : Event.cast spell name teammate ∈ g.evs.drop (NthResolutionTrigger.firstTurnEvent g))
    (team : teamOf g teammate = teamOf g caster) :
    teamCastThisTurn g caster = true := by
  apply List.any_eq_true.mpr
  exact ⟨Event.cast spell name teammate, recent, by simp [team]⟩

theorem surge_unavailable_without_team_cast (R : Rules) (surge : Nat → Nat → Bool) (g : Game)
    (caster name option : Nat) (isSurge : surge name option = true)
    (noCast : teamCastThisTurn g caster = false) :
    altGate (withSurgeCosts R surge) g caster name (some option) = false := by
  simp [altGate, withSurgeCosts, isSurge, noCast]

/-- A warp cast is an actual cast event whose spell paid the
card's designated warp alternative cost. -/
def warpedThisTurn (g : Game) (warp : Nat → Nat → Bool) : Bool :=
  (g.evs.drop (NthResolutionTrigger.firstTurnEvent g)).any fun
    | .cast spell name _ => (g.altp.lookup spell).any (warp name)
    | _ => false

theorem warped_this_turn_iff (g : Game) (warp : Nat → Nat → Bool) :
    warpedThisTurn g warp = true ↔ ∃ spell name player option,
      Event.cast spell name player ∈ g.evs.drop (NthResolutionTrigger.firstTurnEvent g) ∧
        g.altp.lookup spell = some option ∧ warp name option = true := by
  unfold warpedThisTurn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨event, present, holds⟩
    cases event <;> try contradiction
    rename_i spell name player
    cases paid : g.altp.lookup spell with
    | none => simp [paid] at holds
    | some option => exact ⟨spell, name, player, option, present, paid, by simpa [paid] using holds⟩
  · rintro ⟨spell, name, player, option, present, paid, holds⟩
    exact ⟨Event.cast spell name player, present, by simp [paid, holds]⟩

/-- Associate a delayed end-step ability with the alternative cost
that creates it. The cast path records the spell's new identity. -/
def withResolvingDelays (R : Rules) (delay : Nat → Nat → Option Nat) : Rules :=
  { R with castExt := fun name alternative spell =>
    R.castExt name alternative spell ++
      ((alternative.bind (delay name)).toList.map fun (ability : Nat) =>
        (resolvingDelayTag, [Int.ofNat spell, Int.ofNat ability])) }

theorem resolvingDelay_paid (R : Rules) (delay : Nat → Nat → Option Nat)
    (name option spell ability : Nat) (marked : delay name option = some ability) :
    (resolvingDelayTag, [(spell : Int), (ability : Int)]) ∈
      (withResolvingDelays R delay).castExt name (some option) spell := by
  simp [withResolvingDelays, marked]

theorem resolvingDelay_unpaid (R : Rules) (delay : Nat → Nat → Option Nat) (name spell : Nat) :
    (withResolvingDelays R delay).castExt name none spell = R.castExt name none spell := by
  simp [withResolvingDelays]

/-- The delayed ability refers to the particular new incarnation
produced by the recorded spell, including when the spell was a copy. -/
def hasResolvingDelay (g : Game) (permanent ability : Nat) : Bool :=
  g.evs.any fun
    | .zone spell target .stack .battlefield =>
      target == permanent && (g.ext resolvingDelayTag).contains [(spell : Int), (ability : Int)]
    | _ => false

/-- The card data reserves an ability index for this delayed action.
An unrelated trigger at a different index uses the previous rule table. -/
def withResolvingDelayEffect (R : Rules) (paid : Nat → Nat → Bool) (ability : Nat)
    (effect : Nat → EffI) : Rules :=
  let marked := withResolvingDelays R fun name option =>
    if paid name option then some ability else none
  { marked with
    eff := fun key =>
      if key.2 = 2 * ability + 2 then
        EffI.look (fun g => if hasResolvingDelay g key.1 ability then 1 else 0) fun selected =>
          if selected = 1 then effect key.1 else R.eff key
      else R.eff key }

def withDashDelay (R : Rules) (paid : Nat → Nat → Bool) (ability : Nat) : Rules :=
  withResolvingDelayEffect R paid ability (fun id => .leave id .hand)

def withBlitzDelay (R : Rules) (paid : Nat → Nat → Bool) (ability : Nat) : Rules :=
  withResolvingDelayEffect R paid ability (fun id => .sacrifice id)

def withWarpDelay (R : Rules) (paid : Nat → Nat → Bool) (ability : Nat) (cost : Cost) : Rules :=
  withResolvingDelayEffect R paid ability (fun id => KwVisitLoop.warpExile id cost)

private def delayExampleRules : Rules where
  table := ⟨2, by decide⟩
  abil _ := []
  eff _ := .prims 0 []
  cost _ := ⟨{}, 0, 0, {}⟩
  sorc _ := false
  ab _ := []
  mab _ := []
  main := true

example :
    let rules := withDashDelay delayExampleRules (fun name option => name == 1 && option == 0) 7
    let spell : SB.Perm :=
      { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1 }
    let before : Game := { objs := [{ zone := .stack, p := spell }], pls := [], fresh := 2 }
    let entered := moveStackObj (cxMark (rules.castExt 1 (some 0) 1) before) 1 .battlefield
    let queued := entered.dnew.flatMap (fun d => dfire d [.begin (stepCode .endStep) 0])
    let after := queued.foldl (fun g waiting => (rules.eff waiting.ab).run g) entered
    after.evs = [.zone 1 2 .stack .battlefield, .zone 2 entered.fresh .battlefield .hand] := by
  simp [withDashDelay, withResolvingDelayEffect, delayExampleRules, withResolvingDelays,
    cxMark, moveStackObj, resolvingEntryDelays, dfire, DT.lasting, stepCode,
    StickerClock.renewSelected, StickerClock.renewMoved, stackMoveEvents,
    Lay.split, resolvingDelayTag, hasResolvingDelay, EffI.run, moveBf, findBf, onBf, StickerTrace.keepsStickers, battlefieldEntryExt, battlefieldEntryTag,
    entryCounterPlacerTag, entryCounterExt, counterStampTag, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, rkX, entO_id, StickerClock.renew, StickerTrace.tag]

end CR.TurnCastKeywords
