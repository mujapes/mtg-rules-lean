import CR.GameValidAllP4
/-!
# 103.8: the first turn’s draw on the loop

The loop enters every step with `skipX R s X`: in a two-player game, on turn 1 (FC.turnNo = 1, 103.8),
the draw step's draw is replaced by nothing (103.8a, Pregame.first_draw_skipped). Here the other
side of the rule: in every game that is not a two-player game (103.8c), and in every later turn,
the draw replacement is untouched. The first team skips its opening draw through step advancement
(103.8b). The skipX hook also passes
the turn’s day/night state to the step (CR/DayNightLoop).
-/
namespace CR.FirstTurnDraw
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 103.8b and 810.6: on the starting team's first turn, normal advancement
goes from upkeep directly to the first main phase. -/
theorem team_opening_no_draw (n : Nat) (g : Game) (attacked : Bool) (p : TurnPos)
    (hs : sharedPoison g = true) (ht : p.turn = 1) (hu : p.step = .upkeep) :
    advanceG n g attacked p = { p with step := .main1 } := by
  simp [advanceG, hs, ht, hu]

/-- With no added step due, the loop itself skips the opening draw step. -/
theorem team_opening_pnext (R : Rules) (attacked : Bool) (fs : FS)
    (hs : sharedPoison fs.ps.s.g = true) (ht : fs.pos.turn = 1) (hu : fs.pos.step = .upkeep)
    (hq : xqueue R fs = []) (he : R.extra fs.pos = none) :
    pnext R attacked fs = { fs.pos with step := .main1 } := by
  simp [pnext, pnextQ, hu, hq, he, team_opening_no_draw _ _ _ _ hs ht hu]

/-- 103.8a: normal advancement skips the opening draw step at a two-player table. -/
theorem two_player_opening_pnext (R : Rules) (attacked : Bool) (fs : FS)
    (hn : R.table.n = 2) (ht : fs.pos.turn = 1) (hu : fs.pos.step = .upkeep)
    (hq : xqueue R fs = []) (he : R.extra fs.pos = none) :
    pnext R attacked fs = { fs.pos with step := .main1 } := by
  by_cases hs : sharedPoison fs.ps.s.g = true
  · exact team_opening_pnext R attacked fs hs ht hu hq he
  · simp [pnext, pnextQ, hu, hq, he, advanceG, advance, hn, ht, hs]

/-- 800.7: the ordinary opening-turn advance at a multiplayer table
enters the draw step, except under the Two-Headed Giant opening rule. -/
theorem multiplayer_opening_pnext (R : Rules) (attacked : Bool) (fs : FS)
    (multiplayer : 2 < R.table.n) (opening : fs.pos.turn = 1) (upkeep : fs.pos.step = .upkeep)
    (noQueue : xqueue R fs = []) (noExtra : R.extra fs.pos = none) :
    pnext R attacked fs =
      { fs.pos with step := if sharedPoison fs.ps.s.g then .main1 else .draw } := by
  have players : R.table.n ≠ 2 := by omega
  by_cases giant : sharedPoison fs.ps.s.g = true
  · simpa [giant] using team_opening_pnext R attacked fs giant opening upkeep noQueue noExtra
  · simp [pnext, pnextQ, upkeep, noQueue, noExtra, advanceG, advance, players, giant]

/-- THEOREM (103.8c): a draw step that occurs at a multiplayer table uses the ordinary draw replacement hook -/
theorem multi_draws (R : Rules) (s : FC) (X : RCtx) (h : R.table.n ≠ 2) : (skipX R s X).drawR = ReplGame.drawWith X.drawR := by
  simp [skipX, h]

/-- THEOREM (103.8a only on the first turn, 504.1): after turn 1 the draw step's draw is never replaced by the rule -/
theorem later_draws (R : Rules) (s : FC) (X : RCtx) (h : s.turnNo ≠ 1) : (skipX R s X).drawR = ReplGame.drawWith X.drawR := by
  simp [skipX, h]

/-- THEOREM (103.8a): the rule only ever touches the draw replacement (besides handing on the day/night) -/
theorem skip_only_draw (R : Rules) (s : FC) (X : RCtx) :
    ∃ d, skipX R s X = { X with drawR := d, dnNow := dayNightForStep R s } := by
  unfold skipX; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end CR.FirstTurnDraw
