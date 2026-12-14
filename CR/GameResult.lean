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
  | teamWin (team : Nat)
  | draw
  | ongoing
deriving DecidableEq, Repr

/-- the result of a game state with n seats -/
def result (n : Nat) (s : FC) : Result :=
  if EffWinLose.globalDraw s.cc.c.ps.s.g then .draw
  else if gameOver n s then
    match alive n s.cc.c.ps.s.g with
    | [] => .draw
    | w :: _ => if s.cc.c.ps.s.g.team.isSome then .teamWin (teamOf s.cc.c.ps.s.g w) else .win w
  else .ongoing

/-- 104.4a: a finished game with nobody left in it is a draw -/
theorem all_lost_draw (n : Nat) (s : FC) (h2 : 2 ≤ n) (h : alive n s.cc.c.ps.s.g = []) :
    result n s = .draw := by
  by_cases hd : EffWinLose.globalDraw s.cc.c.ps.s.g <;> simp [result, gameOver, h2, h, hd]

/-- 104.2a: a finished game with exactly one player left is won by that player -/
theorem last_wins (n : Nat) (s : FC) (h2 : 2 ≤ n)
    (hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false) (ht : s.cc.c.ps.s.g.team = none) (w : Nat) (h : alive n s.cc.c.ps.s.g = [w]) :
    result n s = .win w := by
  simp [result, gameOver, h2, h, hd, ht]

/-- a game has a winner only if that player is still in it, and at most one player wins -/
theorem winner_alive (n : Nat) (s : FC) (w : Nat) (h : result n s = .win w) :
    w ∈ alive n s.cc.c.ps.s.g := by
  have hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false := by
    cases hd : EffWinLose.globalDraw s.cc.c.ps.s.g <;> simp_all [result]
  have he : gameOver n s = true := by
    cases he : gameOver n s <;> simp_all [result]
  cases ha : alive n s.cc.c.ps.s.g with
  | nil => simp [result, hd, he, ha] at h
  | cons x xs =>
    by_cases ht : s.cc.c.ps.s.g.team.isSome
    · simp [result, hd, he, ha, ht] at h
    · simp [result, hd, he, ha, ht] at h
      simp [← h]

/-- 104.2c: when play ends with a surviving team, record a win for
the team regardless of how many of its players are still in the game. -/
theorem winning_team (n : Nat) (s : FC) (w : Nat) (rest : List Nat)
    (hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false)
    (ht : s.cc.c.ps.s.g.team.isSome = true)
    (he : gameOver n s = true) (hw : alive n s.cc.c.ps.s.g = w :: rest) :
    result n s = .teamWin (teamOf s.cc.c.ps.s.g w) := by
  simp [result, hd, he, hw, ht]

/-- Whether a global or scoped draw was recorded for this seat. -/
def drawnFor (g : Game) (seat : Nat) : Bool :=
  EffWinLose.globalDraw g || (g.ext EffWinLose.drawTag).any (fun row =>
    row.head? == some (-1) && row.tail.contains (seat : Int))

/-- Use the pre-draw state to identify the team members still in the game.
In Emperor, the emperor's draw also gives the team a draw. -/
def teamDrawn (n : Nat) (before after : Game) (team : Nat) : Bool :=
  let members := (alive n before).filter (fun seat => teamOf before seat == team)
  before.team.isSome && !members.isEmpty &&
    (members.all (drawnFor after) ||
      (empG before && before.emp.any (fun emperor => drawnFor after (emperor team))))

theorem all_remaining_draw_team (n : Nat) (before after : Game) (team : Nat)
    (ht : before.team.isSome = true)
    (hm : ∃ seat ∈ alive n before, teamOf before seat = team)
    (hd : ∀ seat ∈ alive n before, teamOf before seat = team → drawnFor after seat = true) :
    teamDrawn n before after team = true := by
  let members := (alive n before).filter (fun seat => teamOf before seat == team)
  obtain ⟨seat, hm, hs⟩ := hm
  have mem : seat ∈ members := List.mem_filter.mpr ⟨hm, by simp [hs]⟩
  have nonempty : members.isEmpty = false := by
    cases hm : members with
    | nil => simp [hm] at mem
    | cons => rfl
  have all : members.all (drawnFor after) = true := by
    apply List.all_eq_true.mpr
    intro player hp
    have ⟨live, sameTeam⟩ := List.mem_filter.mp hp
    exact hd player live (beq_iff_eq.mp sameTeam)
  change (before.team.isSome && !members.isEmpty && (members.all (drawnFor after) || _)) = true
  simp [ht, nonempty, all]

theorem emperor_draw_team (n : Nat) (before after : Game) (team : Nat) (emperor : Nat → Nat)
    (ht : before.team.isSome = true) (he : empG before = true) (hemp : before.emp = some emperor)
    (hm : ∃ seat ∈ alive n before, teamOf before seat = team)
    (hd : drawnFor after (emperor team) = true) :
    teamDrawn n before after team = true := by
  let members := (alive n before).filter (fun seat => teamOf before seat == team)
  obtain ⟨seat, hm, hs⟩ := hm
  have mem : seat ∈ members := List.mem_filter.mpr ⟨hm, by simp [hs]⟩
  have nonempty : members.isEmpty = false := by
    cases hm : members with
    | nil => simp [hm] at mem
    | cons => rfl
  change (before.team.isSome && !members.isEmpty && (_ || (empG before && before.emp.any _))) = true
  simp [ht, nonempty, he, hemp, hd]

end CR.GameResult
