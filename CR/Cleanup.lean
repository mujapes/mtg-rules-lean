/-!
# CR 514 — Cleanup step

* 514.1  discard down to maximum hand size (turn-based, no stack)
* 514.2  simultaneously: remove all marked damage, end "until end of turn" effects
* 514.3  normally no priority
* 514.3a if SBAs would happen or triggers wait: do them, players get priority, and then
         ANOTHER cleanup step follows

The world beyond hand/damage/effects is abstract: `window` = SBA + triggers + priority
(Window.lean/Priority.lean), returning whether anything happened.
Termination of the 514.3a repeat is NOT guaranteed by the CR (an ability can trigger every
cleanup); we model it with fuel and prove: a quiet cleanup is the last one.
-/
namespace CR

structure CS (σ : Type) where
  hand    : Nat          -- active player's hand size
  maxHand : Nat
  damage  : List Nat     -- marked damage per permanent
  eot     : Nat          -- number of live "until end of turn" effects
  rest    : σ

variable {σ : Type}

/-- 514.1 + 514.2. -/
def cleanupTBA (s : CS σ) : CS σ :=
  { s with hand := min s.hand s.maxHand, damage := s.damage.map fun _ => 0, eot := 0 }

/-- one cleanup step, then 514.3a: if `window` reports activity, another cleanup step.
Returns the final state and how many cleanup steps ran. -/
def cleanup (window : CS σ → CS σ × Bool) : Nat → CS σ → CS σ × Nat
  | 0, s => (s, 0)
  | n+1, s =>
    let t := cleanupTBA s
    let (u, busy) := window t
    if busy then let r := cleanup window n u; (r.1, r.2 + 1) else (u, 1)

/-! ## Theorems (all states) -/

theorem tba_hand (s : CS σ) : (cleanupTBA s).hand ≤ s.maxHand := Nat.min_le_right _ _

theorem tba_damage (s : CS σ) : ∀ d ∈ (cleanupTBA s).damage, d = 0 := by
  intro d h; simp [cleanupTBA] at h; obtain ⟨_, _, rfl⟩ := h; rfl

theorem tba_eot (s : CS σ) : (cleanupTBA s).eot = 0 := rfl

/-- 514.1: nobody discards when already at or under the maximum. -/
theorem tba_no_discard (s : CS σ) (h : s.hand ≤ s.maxHand) : (cleanupTBA s).hand = s.hand :=
  Nat.min_eq_left h

/-- 514.3a: a quiet window means exactly one cleanup step. -/
theorem quiet_once (w : CS σ → CS σ × Bool) (n : Nat) (s : CS σ)
    (hq : (w (cleanupTBA s)).2 = false) : (cleanup w (n+1) s).2 = 1 := by
  simp only [cleanup]; rw [hq]; rfl

/-- every extra cleanup step is caused by activity: if the window is never busy,
the step never repeats, whatever the state. -/
theorem never_busy_once (w : CS σ → CS σ × Bool) (hq : ∀ t, (w t).2 = false) (n : Nat) (s : CS σ) :
    (cleanup w (n+1) s).2 = 1 := quiet_once w n s (hq _)

/-- cleanup steps run are bounded by the fuel. -/
theorem steps_le (w : CS σ → CS σ × Bool) : ∀ n (s : CS σ), (cleanup w n s).2 ≤ n
  | 0, _ => Nat.le_refl _
  | n+1, s => by
    simp only [cleanup]; split
    · have := steps_le w n (w (cleanupTBA s)).1; simp_all
    · simp

end CR
