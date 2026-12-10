import CR.GameValidAllP2
/-!
# 614.10a on the loop: anything scheduled for a skipped step won't happen (R34)

The loop advances with `advStepX` (GameValidAllP2): when the next step `pnext` is skipped by an effect
(`Rules.skips`, 500.11/614.10) it is passed as though it didn't exist. Here what that means for
everything scheduled for it (614.10a): no event at all is emitted for it (no "begin" event, so no
"at the beginning of" trigger and no delayed trigger waiting for that step fires: they wait for the
first occurrence that isn't skipped), no object changes (no turn-based action), nothing is put on
the stack or left waiting, and no player gets priority in it.
-/
namespace CR.SkipStep
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (614.10a, 614.1b, 500.11): a skipped step is replaced with nothing: it emits no event and changes no object -/
theorem skipped_nothing (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (h : R.skips (pnext R a fs) = true) :
    (advStepX R X a fs).ps.s.g.evs = fs.ps.s.g.evs ∧ (advStepX R X a fs).ps.s.g.objs = fs.ps.s.g.objs := by
  unfold advStepX; simp only [h, ite_true]; exact ⟨rfl, rfl⟩

/-- THEOREM (614.10a): nothing is put on the stack or left waiting in a skipped step, and nobody gets priority -/
theorem skipped_no_priority (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (h : R.skips (pnext R a fs) = true) :
    (advStepX R X a fs).ps.s.stack = fs.ps.s.stack ∧ (advStepX R X a fs).ps.s.pend = fs.ps.s.pend ∧
    (advStepX R X a fs).ps.stepDone = true := by
  unfold advStepX; simp [h, withXqT]

/-- THEOREM (614.10a, 603.7): the delayed triggers waiting for an event are all still waiting after a skipped step -/
theorem skipped_dels (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (h : R.skips (pnext R a fs) = true) :
    (advStepX R X a fs).ps.s.dels = fs.ps.s.dels := by
  unfold advStepX; simp only [h, ite_true]; rfl

end CR.SkipStep
