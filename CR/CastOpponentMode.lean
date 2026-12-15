import CR.GameValidAllP4

/-! # 601.7 / 700.2e: choosing a spell's mode through an opponent -/

namespace CR.CastOpponentMode
open CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

theorem chooser_input (R : Rules) (g : Game) (caster name mode opponent : Nat)
    (delegated : R.opponentChoosesMode name = true) (picked : castChoiceOpponent g caster = some opponent) :
    opponentModeOK R g caster name mode false =
      (g.picks (opponent, castOpponentModeKey g.fresh) == mode) := by
  simp [opponentModeOK, delegated, picked]

theorem chosen_opponent_live (g : Game) (caster opponent : Nat)
    (picked : castChoiceOpponent g caster = some opponent) :
    opposingTeam g caster opponent = true ∧ (g.pls[opponent]?).any (fun p => !p.lost) = true := by
  simp only [castChoiceOpponent] at picked
  split at picked
  · rename_i eligible
    simp only [Option.some.injEq] at picked
    subst opponent
    exact Bool.and_eq_true_iff.mp eligible
  · contradiction

theorem follows_caster_choice (g : Game) (caster opponent : Nat)
    (picked : g.picks (caster, castChoiceOpponentKey g.fresh) = opponent)
    (inTable : opponent < g.pls.length)
    (opposing : opposingTeam g caster opponent = true)
    (live : (g.pls[opponent]?).any (fun p => !p.lost) = true) :
    castChoiceOpponent g caster = some opponent := by
  have eligible : (opposingTeam g caster opponent && (g.pls[opponent]?).any (fun p => !p.lost)) = true := by
    simp only [opposing, live, Bool.and_self]
  have selected : pickC g caster (castChoiceOpponentKey g.fresh) false g.pls.length g.pls.length
      (fun state seat => opposingTeam state caster seat && (state.pls[seat]?).any (fun p => !p.lost)) = opponent := by
    unfold pickC
    rw [picked]
    simp only [inTable, decide_true, Bool.false_or, Bool.true_and, eligible, ite_true]
  simp only [castChoiceOpponent, selected, eligible, ite_true]

theorem hidden_spells_use_own_choice (R : Rules) (g : Game) (caster name mode : Nat) :
    opponentModeOK R g caster name mode true = true := rfl

theorem delegated_targets_match_inputs (R : Rules) (g : Game) (caster name opponent : Nat)
    (targets : List Tgt) (delegated : R.opponentChoosesTargets name = true)
    (picked : castChoiceOpponent g caster = some opponent)
    (accepted : opponentTargetsOK R g caster name targets false = true) :
    g.picks (opponent, castOpponentTargetKey g.fresh 0) = targets.length ∧
      ∀ p ∈ targets.zipIdx,
        g.picks (opponent, castOpponentTargetKey g.fresh (p.2 + 1)) = castTargetCode p.1 := by
  simpa [opponentTargetsOK, delegated, picked, List.all_eq_true] using accepted

end CR.CastOpponentMode
