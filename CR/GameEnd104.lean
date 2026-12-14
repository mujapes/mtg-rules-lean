import CR.GameResult
import CR.Vanguard
import CR.Commander
import CR.StartLife
/-!
# 103.4b-c, 104.1, 104.3j against the existing machine (R87 coverage)

* 104.1  the game ends exactly when a result (win or draw) is reached
* 103.4b Vanguard starting life 20 plus or minus the life modifier (Vanguard.vgLife on the real Game)
* 103.4c Commander starting life 40 (StartLife.startPl)
* 104.3j 21+ combat damage from the same commander loses (Commander.Ledger / cmdLoses)
-/
namespace CR.GameEnd104
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameResult

/-- 104.1: the game has ended (a player won or it is a draw) exactly when `gameOver` holds;
otherwise the result is `ongoing` -/
theorem ended_iff (n : Nat) (s : FC) : result n s ≠ .ongoing ↔ gameOver n s = true := by
  by_cases hd : EffWinLose.globalDraw s.cc.c.ps.s.g
  · simp [result, gameOver, hd]
  · simp only [result, hd, Bool.false_eq_true, ite_false]
    split
    · rename_i h; simp only [h, iff_true]; split <;> simp <;> split <;> simp
    · rename_i h; simp [h]

/-- 104.4c: the draw effect ends the game and returns the draw result. -/
theorem draw_effect_ends_game (n : Nat) (s : FC) :
    let g := EffWinLose.drawE.run s.cc.c.ps.s.g
    let drawn := { s with cc := { s.cc with c := setGame g s.cc.c } }
    gameOver n drawn = true ∧ result n drawn = .draw := by
  have h := EffWinLose.globalDraw_recorded s.cc.c.ps.s.g
  change (EffWinLose.globalDraw _ || _) = true ∧
    (if EffWinLose.globalDraw _ then .draw else _) = Result.draw
  simp [setGame, h]

/-- 104.1: a won game is not a draw and vice versa (a game ends with exactly one kind of result) -/
theorem win_not_draw (n : Nat) (s : FC) (w : Nat) (h : result n s = .win w) : result n s ≠ .draw := by
  rw [h]; simp

/-- 103.4b: in a Vanguard game every player's starting life is 20 plus its life modifier -/
theorem vanguard_start_life (lm : Nat → Int) (g : Game) (i : Nat) (p : SB.Pl) (h : g.pls[i]? = some p) :
    ∃ q, (Vanguard.vgLife lm g).pls[i]? = some q ∧ q.life = 20 + lm i :=
  ⟨_, Vanguard.vgLife_life lm g i p h, rfl⟩

/-- 103.4c: in a Commander game each player starts with 40 life (and does not lose at once) -/
theorem commander_start_life : (StartLife.startPl StartLife.commanderLife).life = 40 ∧
    SB.loses (StartLife.startPl StartLife.commanderLife) = false :=
  ⟨rfl, (StartLife.commander_start 0).2⟩

/-- 104.3j: a player dealt 21 or more combat damage by one of the commanders loses -/
theorem cmd21_loses (L : Cmd.Ledger) (cmds : List Nat) (pl c : Nat) (hc : c ∈ cmds)
    (h : 21 ≤ L.dealt pl c) : Cmd.cmdLoses L cmds pl = true := by
  simp only [Cmd.cmdLoses, List.any_eq_true, decide_eq_true_eq]; exact ⟨c, hc, h⟩

/-- 104.3j: combat damage from a commander accumulates over the course of the game: after
recording `n` more combat damage the ledger holds the old total plus `n` -/
theorem cmd_accumulates (L : Cmd.Ledger) (pl c n : Nat) :
    (Cmd.record L pl c n true).dealt pl c = L.dealt pl c + n := by
  simp [Cmd.record]

/-- 104.3j: only COMBAT damage counts toward the commander loss -/
theorem cmd_noncombat (L : Cmd.Ledger) (cmds : List Nat) (pl q c n : Nat) :
    Cmd.cmdLoses (Cmd.record L q c n false) cmds pl = Cmd.cmdLoses L cmds pl := rfl

end CR.GameEnd104
