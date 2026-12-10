import CR.StepPriority
/-!
# R101: per-step priority rules on the loop's step advance `advStepX`

Each theorem: when the loop enters the named step (not skipped), the active player holds priority
and the step's priority window is open (`stepDone = false`), for every game.
-/
namespace CR.SplitR101a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem prio_in (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (st : Step)
    (hst : (pnext R a fs).step = st) (hu : st ≠ .untap) (hc : st ≠ .cleanup)
    (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  ⟨StepPriority.gets_priority R X a fs hs (by rw [hst]; exact StepPriority.prio_steps st hu hc),
   (StepPriority.holder_active R X a fs).1⟩

/-- 504.2: after the draw step's turn-based action the active player gets priority -/
theorem draw_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .draw) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  prio_in R X a fs _ h (by decide) (by decide) hs

/-- 505.6: the active player gets priority in the main phase -/
theorem main_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .main1 ∨ (pnext R a fs).step = .main2) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active := by
  rcases h with h | h
  · exact prio_in R X a fs _ h (by decide) (by decide) hs
  · exact prio_in R X a fs _ h (by decide) (by decide) hs

/-- 507.2: the active player gets priority in the beginning of combat step -/
theorem begincombat_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .beginCombat) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  prio_in R X a fs _ h (by decide) (by decide) hs

/-- 509.2: the active player gets priority in the declare blockers step -/
theorem blockers_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .blockers) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  prio_in R X a fs _ h (by decide) (by decide) hs

/-- 510.3: the active player gets priority in the combat damage step -/
theorem damage_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .damage) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  prio_in R X a fs _ h (by decide) (by decide) hs

/-- 513.1: the active player gets priority in the end step -/
theorem end_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS)
    (h : (pnext R a fs).step = .endStep) (hs : R.skips (pnext R a fs) = false) :
    (advStepX R X a fs).ps.stepDone = false ∧
    (advStepX R X a fs).ps.holder = (advStepX R X a fs).pos.active :=
  prio_in R X a fs _ h (by decide) (by decide) hs

end CR.SplitR101a
