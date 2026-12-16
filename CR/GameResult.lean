import CR.GameLeaveAll
import CR.ReplGame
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

/-- 407.4: the instruction moves an object only for its owner. -/
def anteObject (player id : Nat) : EffI :=
  .look (fun g => if anteEnabled g && (objById g id).any (fun o => o.owner == player && o.zone != .ante)
      then 1 else 0) fun allowed =>
    if allowed == 1 then ReplGame.replT (.move id .ante) else .prims id []

/-- Physical cards that change legal ownership at the end. A card
removed by terminal two-player pruning retains its last in-game ID. -/
def anteAwards (n : Nat) (s : FC) : List (Nat × Nat) :=
  match result n s with
  | .win player =>
    let g := s.cc.c.ps.s.g
    let retained := g.objs.filterMap fun o =>
      if o.zone == .ante && !o.token && !o.copy && !o.emblem then some o.p.id else none
    let removed := (g.ext GameLeaveAll.removedAnteTag).filterMap fun
      | [id, _] => some id.toNat
      | _ => none
    (retained ++ removed).eraseDups.map fun id => (id, player)
  | _ => []

theorem ante_awards_individual_winner (n : Nat) (s : FC) (card player : Nat)
    (award : (card, player) ∈ anteAwards n s) : result n s = .win player := by
  unfold anteAwards at award
  split at award
  · rename_i winner outcome
    obtain ⟨_, _, equal⟩ := List.mem_map.mp award
    have same : winner = player := congrArg Prod.snd equal
    exact outcome.trans (congrArg Result.win same)
  all_goals simp at award

private def anteExample : Game :=
  let card : SB.Perm :=
    { id := 0, ctrl := 1, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  enableAnte { objs := [{ zone := .hand, p := card, owner := 1 }], fresh := 1, pls := [] }

theorem only_owner_antes :
    let attempted := (anteObject 0 0).run anteExample
    let accepted := (anteObject 1 0).run anteExample
    attempted.evs = [] ∧ accepted.evs = [.zone 0 1 .hand .ante] ∧
      (objById accepted 1).any (fun o => o.owner == 1 && o.zone == .ante) = true := by
  decide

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

theorem terminal_ante_awards_loser_card :
    let alivePlayer : SB.Pl := { life := 9, poison := 0, drewEmpty := false, lost := false }
    let lostPlayer : SB.Pl := { alivePlayer with lost := true }
    let card : SB.Perm :=
      { id := 0, ctrl := 1, name := 1, tough := 2, damage := 0, dt := false,
        legend := false, creatureOrBattle := true }
    let game : Game :=
      { objs := [{ zone := .ante, p := card, owner := 1 },
                 { zone := .ante, p := { card with id := 1, ctrl := 0 }, owner := 0 }]
        fresh := 2, pls := [alivePlayer, lostPlayer] }
    let after := GameLeaveAll.purge 1 { g := enableAnte game }
    let priority : PS := { s := after, active := 0, holder := 0, passes := 0 }
    let finished : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [] } } }
    anteAwards 2 finished = [(1, 0), (0, 0)] := by
  decide

end CR.GameResult
