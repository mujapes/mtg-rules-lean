import CR.Window
/-!
# 704.1, 704.2: state-based actions happen automatically exactly when a condition is met
On every SBA system (CR.SBASys, the one the priority window runs): the check changes the
state iff some SBA applies; no player input enters `sbaFix` (it is a function of the state).
-/
namespace CR.SBAAuto
open CR
variable {σ : Type}

/-- 704.1: whenever some state-based action applies, the check does something
(the progress measure strictly drops) -/
theorem acts_when_applies (W : SBASys σ) (s : σ) (h : W.applies s = true) : sbaFix W s ≠ s := by
  intro he
  have := sbaFix_done W s
  rw [he, h] at this
  exact Bool.noConfusion this

/-- 704.1, 704.2: the check changes the state iff some state-based action applies -/
theorem changes_iff (W : SBASys σ) (s : σ) : sbaFix W s ≠ s ↔ W.applies s = true := by
  constructor
  · intro hne; cases ha : W.applies s
    · exact absurd (sbaFix_idle W s ha) hne
    · rfl
  · exact acts_when_applies W s
end CR.SBAAuto
