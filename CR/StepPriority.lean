import CR.GameValidAllP2
/-!
# 503.1 / 504.2 / 505.6 / 507.2 / 509.2 / 510.3 / 513.1 (+117.3a, 502.4, 514.3): who gets priority
when a step begins, on the loop's step advance `advStepX` (R21)

* in every new step the priority holder is the active player (117.3a "the active player receives
  priority"), and the PS active player is the turn position's
* a step that is not skipped and is not untap or cleanup is a priority step: after its turn-based
  actions the active player gets priority (stepDone = false): upkeep 503.1, draw 504.2, main 505.6,
  beginning of combat 507.2, declare blockers 509.2 (and attackers 508.2), combat damage 510.3,
  end of combat, end step 513.1
* untap (502.4) gives no priority; cleanup gives none unless something happened (514.3a)
* a skipped step gives no priority (500.11)
-/
namespace CR.StepPriority
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 117.3a: when a step begins, the active player holds priority -/
theorem holder_active (R : Rules) (X : RCtx) (a : Bool) (fs : FS) :
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active ∧
    (advStepX R X a fs).ps.active = (advStepX R X a fs).pos.active := by
  unfold advStepX; dsimp only; split <;> exact ⟨rfl, rfl⟩

/-- 503.1/504.2/505.6/507.2/509.2/510.3/513.1: a step that is not skipped, untap or cleanup gives
the active player priority -/
theorem gets_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (hs : skipsAt R a fs = false) (hp : noPrio (pnext R a fs).step = false) :
    (advStepX R X a fs).ps.stepDone = false := by
  unfold advStepX; dsimp only
  rw [if_neg (by simp [hs])]
  simp [hp]

/-- 502.4: no player receives priority in the untap step -/
theorem untap_no_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (hu : (pnext R a fs).step = .untap) :
    (advStepX R X a fs).ps.stepDone = true := by
  unfold advStepX; dsimp only
  split
  · rfl
  · simp [hu, noPrio]

/-- 500.11: a skipped step gives no priority (and runs nothing: the window state is kept) -/
theorem skipped_no_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (hs : skipsAt R a fs = true) :
    (advStepX R X a fs).ps.stepDone = true ∧ (advStepX R X a fs).ps.s =
      { withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs with
        g := let p := pnext R a fs
             let g := (withXqT (pnextQ R a fs).2 R.table.n p fs).g
             ReplGame.skipWb g (skipWriteSeat g p) p.step } := by
  unfold advStepX; dsimp only; rw [if_pos hs]; exact ⟨rfl, rfl⟩

/-- the priority steps, by name -/
theorem prio_steps (s : Step) (h : s ≠ .untap) (h' : s ≠ .cleanup) : noPrio s = false := by
  cases s <;> simp_all [noPrio]

end CR.StepPriority
