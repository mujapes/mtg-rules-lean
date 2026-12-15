import CR.GameValidAllP1
/-!
# 703 turn-based actions on the loop (R33)

The loop takes a step's turn-based actions in `entW0` (GameValidAllP1) as the step begins, before
any player gets priority (703.3: no player receives priority during them; 703.2: they don't use the
stack, 703.1a: "at the beginning of" abilities are triggered abilities collected afterwards by begT):
* 703.4a/703.4c untap step: the phasing event first, then untapping (phUntap = untap after phStep);
  703.4b (day/night check) is made by fcstep at the turn change (FC.dn, dnTurn) and handed to the step (RCtx.dnNow); its 702.145c/f
  transforms follow the phasing and untapping (dnEnter, R34; CR/DayNightLoop).
* 703.4d draw step: the active player draws (drawC), then the SBA/trigger window.
* 703.4n/703.4p cleanup: over the maximum hand size the discard comes first (the step waits for the
  discard input), otherwise damage removal and "this turn" effects end (cleanupG) at once.
* 703.4e-703.4m (scheme, lore counters, attractions, defending player choice, declarations,
  damage assignment and dealing) are taken by their own loop inputs (combat: FIn declarations,
  510.1/510.2 damageStep), not by entW0 (stated where those inputs are formalised).
-/
namespace CR.TurnBasedLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (703.4d, 504.1): entering the draw step, the active seats draw, then the window runs -/
theorem draw_step (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .draw) :
    entW0 R X p s = window (wsys R.abil) R.table.n p.active { s with g := drawStepC X p.active s.g } := by
  simp [entW0, h]

/-- 805.4b: each live teammate appears in the draw sequence exactly once. -/
theorem shared_draw_seats (ap : Nat) (g : Game) (hs : teamTurns g = true) :
    (drawStepSeats ap g).Nodup ∧
    ∀ seat, seat ∈ drawStepSeats ap g ↔ seat < g.pls.length ∧ teamOf g seat = teamOf g ap ∧
      (g.pls[seat]?).any (fun pl => !pl.lost) = true := by
  unfold drawStepSeats
  simp only [hs, ite_true, mates]
  refine ⟨(List.nodup_range.filter _).filter _, ?_⟩
  intro seat
  simp [and_comm]

/-- THEOREM (703.4a/b/c, 502.1-502.3): entering the untap step, phasing, untapping, then the day/night transforms (R34, CR/DayNightLoop) -/
theorem untap_step (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .untap) :
    entW0 R X p s = { s with g := dnEnter X p (phUntap p.active s.g) } := by
  simp [entW0, h, enterP, loreG, tbaG]

/-- THEOREM (703.4b position, 502.2/502.3): the untap step's untapping reads the board after the phasing event -/
theorem phUntap_order (ap : Nat) (g : Game) :
    phUntap ap g = { phStep ap g with
      objs := (phStep ap g).objs.map (untapIn (phStep ap g) ap)
      ext := fun tag => if tag = exertTag then expireExert (phStep ap g) ap else (phStep ap g).ext tag
      blkd := [] } := rfl

/-- THEOREM (703.4n then 703.4p, 514.1/514.2): over the maximum hand size nothing else happens yet -/
theorem cleanup_waits (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .cleanup) (ho : turnOverMax R s.g p.active = true) :
    entW0 R X p s = s := by
  simp [entW0, h, ho]

/-- THEOREM (703.4p): otherwise damage removal and the end of "this turn" effects happen at once -/
theorem cleanup_acts (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .cleanup) (ho : turnOverMax R s.g p.active = false) :
    entW0 R X p s = { s with g := cleanupG s.g } := by
  have hd : dnEnter X p (cleanupG s.g) = cleanupG s.g := by simp [dnEnter, flipT, h]
  simp [entW0, h, ho, enterP, hd, enter, loreG, tbaG]

/-- In a cleanup that can proceed, the phase-entry action ends the
effects marked to expire at end of turn. -/
theorem cleanup_ends_turn_effects (R : Rules) (X : RCtx) (p : TurnPos) (s : WG)
    (step : p.step = .cleanup) (handOK : turnOverMax R s.g p.active = false) :
    (entW0 R X p s).g.ceffs = s.g.ceffs.filter (fun e => !e.2.2.2) ∧
    (entW0 R X p s).g.kweffs = s.g.kweffs.filter (fun e => !e.dur.isEot) ∧
    (entW0 R X p s).g.cleanups = s.g.cleanups + 1 := by
  rw [cleanup_acts R X p s step handOK]
  exact ⟨rfl, rfl, rfl⟩

/-- THEOREM (703.2/703.3): a turn-based action outside the draw step puts nothing on the stack and
gives no priority: the stack and the waiting triggers are untouched -/
theorem tba_no_stack (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step ≠ .draw) :
    (entW0 R X p s).stack = s.stack ∧ (entW0 R X p s).pend = s.pend := by
  unfold entW0; rw [if_neg h]; split <;> exact ⟨rfl, rfl⟩

end CR.TurnBasedLoop
