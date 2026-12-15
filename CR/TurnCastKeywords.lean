import CR.GameValidAllP4
import CR.NthResolutionTrigger

/-! # Surge and warp in the current turn's cast history -/

namespace CR.TurnCastKeywords
open CR.Gm CR.GameValid CR.GameValidAll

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

end CR.TurnCastKeywords
