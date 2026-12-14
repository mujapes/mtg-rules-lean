import CR.GameValidAllP5
/-!
# 500.7 extra turns created by effects, on the loop (R31, GAPS 337 (4): 702.174g gift an extra turn)

R31 hub: `Game.xturns` lists the players owed extra turns, most recently created first. An effect
adds one (bookkeeping: `extraTurnE pl`). When the loop starts a new turn (advanceG, the untap step
of the next turn) the turn goes to the first listed player still in the game (`xtNext`), before the
normal turn order (500.7: "directly after this turn"; several: most recent first), and that entry
(with any skipped entries of players who left, 800.4a) is removed (`withXT`).
* extraTurnE_run: the effect puts pl first (most recently created)
* next_is_extra: the next turn goes to the owed player
* next_normal: with nobody owed, the normal next seat (800.4a / 102.1)
* lifo: two extra turns: the one created last is taken first
* extra_left_skipped: an extra turn owed to a player who has left is skipped
* used_up: the extra turn taken is removed from the list
* giftTurnE: 702.174g "an extra turn" gift = the gift event + the extra turn for the opponent
-/
namespace CR.ExtraTurnLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 500.7: "pl takes an extra turn after this one" -/
def extraTurnE (pl : Nat) : EffI :=
  .book (fun g => { g with xturns := pl :: g.xturns }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem extraTurnE_run (pl : Nat) (g : Game) : ((extraTurnE pl).run g).xturns = pl :: g.xturns := rfl

/-- THEOREM (500.7): the next turn goes to the player owed the most recent extra turn (still in) -/
theorem next_is_extra (n : Nat) (g : Game) (a : Bool) (p : TurnPos) (pl : Nat)
    (hu : (advance n a p).step = .untap) (hx : xtNext n g = some pl) : (advanceG n g a p).active = pl := by
  have hn : p.step ≠ .upkeep := by
    intro h
    simp [advance, h] at hu
    split at hu <;> contradiction
  simp [advanceG, hn, hu, hx]

/-- THEOREM (102.1/800.4a): nobody owed an extra turn: the normal next seat -/
theorem next_normal (n : Nat) (g : Game) (a : Bool) (p : TurnPos)
    (hu : (advance n a p).step = .untap) (hx : xtNext n g = none) : (advanceG n g a p).active = nextSeat n g p.active := by
  have hn : p.step ≠ .upkeep := by
    intro h
    simp [advance, h] at hu
    split at hu <;> contradiction
  simp [advanceG, hn, hu, hx]

/-- 805.4: ordinary Two-Headed Giant turns advance to the next live opposing
team, even if a teammate is still in the next seat. -/
theorem next_normal_opposing (n : Nat) (g : Game) (a : Bool) (p : TurnPos)
    (hu : (advance n a p).step = .untap) (hx : xtNext n g = none)
    (hs : teamTurns g = true)
    (h : ∃ k, k < n ∧ (g.pls[(p.active + 1 + k) % n]?).any (fun x => !x.lost) = true ∧
      teamOf g ((p.active + 1 + k) % n) ≠ teamOf g p.active) :
    teamOf g (advanceG n g a p).active ≠ teamOf g p.active := by
  rw [next_normal n g a p hu hx]
  exact nextSeat_opposing n g p.active hs h

/-- THEOREM (500.7 "most recently created is taken first"): after a second extra-turn effect the
newest owed player (in the game) takes the next turn -/
theorem lifo (n : Nat) (g : Game) (pl : Nat) (h : xtOK n ((extraTurnE pl).run g) pl = true) :
    xtNext n ((extraTurnE pl).run g) = some pl := by
  simp [xtNext, extraTurnE_run, h]

/-- 805.8: an extra turn granted to a live Two-Headed Giant player belongs
to that player's team. Both teammates remain eligible throughout that turn. -/
theorem granted_extra_team (n : Nat) (g : Game) (a : Bool) (p : TurnPos) (pl seat : Nat)
    (hu : (advance n a p).step = .untap) (hs : teamTurns g = true)
    (hok : xtOK n ((extraTurnE pl).run g) pl = true)
    (hl : (g.pls[seat]?).any (fun player => !player.lost) = true) :
    seatAllowed g (advanceG n ((extraTurnE pl).run g) a p).active seat = true ↔
      teamOf g pl = teamOf g seat := by
  rw [next_is_extra n _ a p pl hu (lifo n g pl hok)]
  exact seatAllowed_shared_iff g pl seat hs hl

/-- 805.8: a live teammate's skip replacement participates in the shared
turn, phase, or step. The selected replacement can belong to either seat. -/
theorem shared_skip_selected (g : Game) (p : TurnPos) (seat : Nat)
    (hs : teamTurns g = true) (ht : seat ∈ mates g p.active)
    (hl : (g.pls[seat]?).any (fun player => !player.lost) = true)
    (hskip : ReplGame.skipNow g seat p.step = true) :
    (skipReplacement g p).isSome = true := by
  have hm : seat ∈ p.active :: skipTeammates g p.active := by
    by_cases he : seat = p.active
    · simp [he]
    · apply List.mem_cons_of_mem
      simp [skipTeammates, hs, ht, he, hl]
  unfold skipReplacement
  cases hr : (p.active :: skipTeammates g p.active).find?
      (fun s => ReplGame.skipNow g s p.step) with
  | none =>
    have hn := List.find?_eq_none.mp hr seat hm
    simp [hskip] at hn
  | some _ => rfl

/-- THEOREM (800.4a): an extra turn owed to a player who has left the game is skipped -/
theorem extra_left_skipped (n : Nat) (g : Game) (pl : Nat) (rest : List Nat) (hl : g.xturns = pl :: rest)
    (h : xtOK n g pl = false) : xtNext n g = rest.find? (xtOK n g) := by
  simp [xtNext, hl, h]

/-- THEOREM (500.7): the extra turn taken is used up: the list keeps only what follows it -/
theorem used_up (n : Nat) (p : TurnPos) (s : WG) (pl : Nat) (rest : List Nat) (hu : p.step = .untap)
    (hl : s.g.xturns = pl :: rest) (h : xtOK n s.g pl = true) : (withXT n p s).g.xturns = rest := by
  have hx : (xtNext n s.g).isSome = true := by simp [xtNext, hl, h]
  simp [withXT, xtAfter, hu, hx, hl, h]

/-- 702.174g: the gift "an extra turn": the opponent gets an extra turn after this one, and the
gift is given (702.174c event) -/
def giftTurnE (pl opp : Nat) : EffI :=
  .seq (extraTurnE opp) (.book (fun g => { g with evs := g.evs ++ [.gift pl opp] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

theorem giftTurn_run (pl opp : Nat) (g : Game) :
    ((giftTurnE pl opp).run g).xturns = opp :: g.xturns ∧ ((giftTurnE pl opp).run g).evs = g.evs ++ [.gift pl opp] :=
  ⟨rfl, rfl⟩

end CR.ExtraTurnLoop
