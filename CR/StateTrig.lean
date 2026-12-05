/-!
# 603.8 state triggers
Triggers whenever its state condition is true; doesn't trigger again while an instance of it
is pending (waiting or on the stack) — only after that resolves, is countered, or otherwise
leaves the stack. Generic over state σ.
-/
namespace CR.STrig

variable {σ : Type}

/-- check at any moment: fire iff condition holds and no instance is pending -/
def check (cond : σ → Bool) (pending : Bool) (s : σ) : Bool := cond s && !pending

theorem no_double (cond : σ → Bool) (s : σ) : check cond true s = false := by simp [check]

theorem fires_when_free (cond : σ → Bool) (s : σ) (h : cond s = true) : check cond false s = true := by simp [check, h]

/-- run over a sequence of states; `resolvesAt i` = the pending instance left the stack before state i.
Returns the number of times it triggered. -/
def run (cond : σ → Bool) : List (σ × Bool) → Bool → Nat
  | [], _ => 0
  | (s, leaves) :: r, pend =>
    let pend := pend && !leaves
    if check cond pend s then 1 + run cond r true else run cond r pend

/-- if the pending instance never leaves the stack, it triggers at most once -/
theorem at_most_once (cond : σ → Bool) (l : List σ) (p : Bool) :
    run cond (l.map (·, false)) p ≤ 1 := by
  have z : ∀ l : List σ, run cond (l.map (·, false)) true = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons s r ih => simp [run, check, ih]
  induction l generalizing p with
  | nil => simp [run]
  | cons s r ih =>
    simp only [List.map_cons, run, Bool.not_false, Bool.and_true]
    split
    · rw [z]; omega
    · exact ih p
end CR.STrig
