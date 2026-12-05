/-! "is" vs "becomes" on entering (HOLES #75, 611.2e/614.12). An effect worded "is/has"
applies as the permanent enters (enter triggers see it); "becomes/gains" applies just
after (enter triggers don't). Same resulting characteristic, different trigger result.
Proved: the trigger outcome is not a function of the final state alone — it needs a
per-effect timing flag. Perfected: every such effect carries an explicit flag
(asEnters | afterEnters) instead of relying on the English verb. -/

inductive Timing where | asEnters | afterEnters
deriving DecidableEq

/-- final characteristic (e.g. "is a creature") is the same; did an enter trigger that
checks the characteristic see it? -/
def finalChar (_t : Timing) : Bool := true
def triggerSees : Timing → Bool
  | .asEnters => true
  | .afterEnters => false

theorem same_final : finalChar .asEnters = finalChar .afterEnters := rfl
theorem different_trigger : triggerSees .asEnters ≠ triggerSees .afterEnters := by decide

/-- no function of the final state reproduces the trigger outcome -/
theorem needs_flag : ¬ ∃ f : Bool → Bool, ∀ t, triggerSees t = f (finalChar t) := by
  intro ⟨f, h⟩
  have a := h .asEnters; have b := h .afterEnters
  simp only [triggerSees, finalChar] at a b
  rw [← a] at b; cases b
