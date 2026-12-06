/-!
# GAP 5/6 (104.4b mandatory loops -> draw; "somehow", no detection method)
Our rule: with NO player choices left (every action mandatory), the game is a function
`step : S → S`. If a full state ever repeats, the game repeats forever: it can never reach any
state outside the cycle, so no one can ever win/stop it -> draw (104.4b). Detection = state hash
repeat (hash collision checked by full equality). A loop with an optional action is NOT this
(the step is not a function), matching 104.4b ("no way to stop").
-/
namespace CR.LoopDraw

def run {S} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => run step n (step s)

theorem run_add {S} (step : S → S) (a b : Nat) (s : S) : run step (a + b) s = run step b (run step a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; simp [run, ih]

/-- a repeat at i, period p: shifting any later time by p changes nothing -/
theorem shift {S} (step : S → S) (s : S) (i p : Nat)
    (h : run step (i + p) s = run step i s) (m : Nat) : run step (i + p + m) s = run step (i + m) s := by
  rw [run_add, h, ← run_add]

/-- so a "game over" state not seen before time i+p is never reached: calling the draw is safe -/
theorem never_reaches {S} (step : S → S) (s : S) (i p : Nat) (hp : 0 < p)
    (h : run step (i + p) s = run step i s) (bad : S → Prop)
    (hseen : ∀ t, t < i + p → ¬ bad (run step t s)) : ∀ t, ¬ bad (run step t s) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases ht : t < i + p
    · exact hseen t ht
    · have e := shift step s i p h (t - (i + p))
      rw [show i + p + (t - (i + p)) = t by omega] at e
      rw [e]; exact ih _ (by omega)
end CR.LoopDraw
