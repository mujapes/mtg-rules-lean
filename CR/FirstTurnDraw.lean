import CR.GameValidAllP4
/-!
# 103.8, 103.8a, 103.8c: the first turn's draw on the loop (R34)

The loop enters every step with `skipX R s X`: in a two-player game, on turn 1 (FC.turnNo = 1, 103.8),
the draw step's draw is replaced by nothing (103.8a, Pregame.first_draw_skipped). Here the other
side of the rule: in every game that is not a two-player game (103.8c), and in every later turn,
the draw is untouched. 103.8b (Two-Headed Giant: the team who plays first skips) is not modelled:
the loop has no teams, so a 2HG table of four seats draws on turn 1 (GAPS 343). (skipX also hands
the step the day/night of the turn, R34 GAPS 341: CR/DayNightLoop.)
-/
namespace CR.FirstTurnDraw
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (103.8c): with any number of players other than two, nobody's first draw is skipped (core item 2: the draw goes through the game's replacement rows, ReplGame.drawWith) -/
theorem multi_draws (R : Rules) (s : FC) (X : RCtx) (h : R.table.n ≠ 2) : (skipX R s X).drawR = ReplGame.drawWith X.drawR := by
  simp [skipX, h]

/-- THEOREM (103.8a only on the first turn, 504.1): after turn 1 the draw step's draw is never replaced by the rule -/
theorem later_draws (R : Rules) (s : FC) (X : RCtx) (h : s.turnNo ≠ 1) : (skipX R s X).drawR = ReplGame.drawWith X.drawR := by
  simp [skipX, h]

/-- THEOREM (103.8a): the rule only ever touches the draw replacement (besides handing on the day/night) -/
theorem skip_only_draw (R : Rules) (s : FC) (X : RCtx) :
    ∃ d, skipX R s X = { X with drawR := d, dnNow := dnTurn s.cc.c.ps.s.g s.pos.active s.casts s.dn, reps := fun g sp => ReplGame.withRows (X.reps g sp) g sp } := by
  unfold skipX; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end CR.FirstTurnDraw
