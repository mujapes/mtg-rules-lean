import CR.CovW3_W2b
/-!
# W3: "only after [a player's] upkeep step" with several upkeeps (503.2)

With step beginnings logged (W3 hub), a card's window can count the upkeep steps begun this turn:
`afterUpkeep` = at least one upkeep began and we are not inside the first one; so with several upkeep
steps the spell may be cast any time after the first upkeep step ends.
-/
namespace CR.CovW3_W2c
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovW2b_K03 CR.CovW3_W2b

def afterUpkeep (pos : TurnPos) (g : Game) : Bool :=
  decide (1 ≤ begun g (stepCode .upkeep)) && !(pos.step == .upkeep && begun g (stepCode .upkeep) == 1)

/-- THEOREM (503.2): before any upkeep step began, or during the first one, the spell can't be cast -/
theorem not_before_first_upkeep_ends (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hR : R.castWhen o.p.name = afterUpkeep)
    (h : begun s.cc.c.ps.s.g (stepCode .upkeep) = 0 ∨ (s.pos.step = .upkeep ∧ begun s.cc.c.ps.s.g (stepCode .upkeep) = 1)) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  refine window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf ?_
  rw [hR]; unfold afterUpkeep
  rcases h with h | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2]

/-- THEOREM (503.2): in a later upkeep step (a second upkeep this turn) the window is open -/
theorem open_in_second_upkeep (pos : TurnPos) (g : Game) (h : 2 ≤ begun g (stepCode .upkeep)) :
    afterUpkeep pos g = true := by
  unfold afterUpkeep
  have e : (begun g (stepCode .upkeep) == 1) = false := by simp; omega
  simp [e]; omega

end CR.CovW3_W2c
