import CR.GameValidAll
/-!
# 104 game results

* 104.2a the last player remaining wins
* 104.4a if all remaining players lose at the same time, the game is a draw
-/
namespace CR.GameResult
open CR CR.Gm CR.GameValid CR.GameValidAll

inductive Result where
  | win (p : Nat)
  | draw
  | ongoing
deriving DecidableEq, Repr

/-- the result of a game state with n seats -/
def result (n : Nat) (s : FC) : Result :=
  if EffWinLose.globalDraw s.cc.c.ps.s.g then .draw
  else if gameOver n s then
    match alive n s.cc.c.ps.s.g with
    | [w] => .win w
    | _ => .draw
  else .ongoing

/-- 104.4a: a finished game with nobody left in it is a draw -/
theorem all_lost_draw (n : Nat) (s : FC) (h2 : 2 ≤ n) (h : alive n s.cc.c.ps.s.g = []) :
    result n s = .draw := by
  by_cases hd : EffWinLose.globalDraw s.cc.c.ps.s.g <;> simp [result, gameOver, h2, h, hd]

/-- 104.2a: a finished game with exactly one player left is won by that player -/
theorem last_wins (n : Nat) (s : FC) (h2 : 2 ≤ n)
    (hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false) (w : Nat) (h : alive n s.cc.c.ps.s.g = [w]) :
    result n s = .win w := by
  simp [result, gameOver, h2, h, hd]

/-- a game has a winner only if that player is still in it, and at most one player wins -/
theorem winner_alive (n : Nat) (s : FC) (w : Nat) (h : result n s = .win w) :
    w ∈ alive n s.cc.c.ps.s.g := by
  unfold result at h
  split at h
  · cases h
  split at h
  · split at h
    · rename_i x hx; cases h; rw [hx]; simp
    · cases h
  · cases h

end CR.GameResult
