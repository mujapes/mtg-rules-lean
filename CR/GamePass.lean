import CR.GamePrio
import CR.Priority
/-!
# Priority passing on the combined game (117.3-117.4, 608, 500.2)

Priority.lean's round logic, with resolution = GamePrio.resolveTop on the whole game.
* 117.3d a pass that is not the last in a round hands priority on
* 117.4  all players pass in succession: top object resolves (then the active player gets
         priority, 117.3b, after the 117.5 window) — or, on an empty stack, the step ends
* 117.3c casting/activating: object goes on the stack, the same player keeps priority
-/
namespace CR.Gm

structure PS where
  s        : WG
  active   : Nat
  holder   : Nat
  passes   : Nat
  stepDone : Bool := false

def gpass (t : CR.Table) (abil : Nat → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS) : PS :=
  if p.passes + 1 < t.n then { p with holder := CR.next t p.holder, passes := p.passes + 1 }
  else match p.s.stack with
    | [] => { p with passes := 0, stepDone := true }
    | _ :: _ => { p with s := resolveTop abil eff t.n p.active p.s, holder := p.active, passes := 0 }

def gact (p : PS) (x : Nat × Nat) : PS := { p with s := { p.s with stack := x :: p.s.stack }, passes := 0 }

/-! ## Theorems (all game states, all effects) -/

theorem gpass_rotates (t) (abil) (eff) (p : PS) (h : p.passes + 1 < t.n) :
    (gpass t abil eff p).holder = CR.next t p.holder ∧ (gpass t abil eff p).s = p.s := by
  unfold gpass; rw [if_pos h]; exact ⟨rfl, rfl⟩

/-- 117.4 + 117.3b + 117.5: a completed round on a non-empty stack resolves the top,
gives the active player priority, and the game is ready (no SBA, nothing waiting). -/
theorem gpass_resolves (t) (abil) (eff) (p : PS) (h : ¬ p.passes + 1 < t.n) (hs : p.s.stack ≠ []) :
    (gpass t abil eff p).holder = p.active ∧ (gpass t abil eff p).passes = 0 ∧
    applies (gpass t abil eff p).s.g = false ∧ (gpass t abil eff p).s.pend = [] := by
  unfold gpass; rw [if_neg h]
  cases hst : p.s.stack with
  | nil => exact absurd hst hs
  | cons x rest =>
    simp only
    exact ⟨trivial, trivial, resolve_ready abil eff t.n p.active p.s (by simp [hst])⟩

/-- 500.2: the step ends only when everyone passed in succession with an empty stack. -/
theorem gpass_step_end (t) (abil) (eff) (p : PS) (hd : p.stepDone = false)
    (he : (gpass t abil eff p).stepDone = true) : ¬ p.passes + 1 < t.n ∧ p.s.stack = [] := by
  unfold gpass at he; split at he
  · simp_all
  · rename_i h; refine ⟨h, ?_⟩
    cases hst : p.s.stack with
    | nil => rfl
    | cons x rest => rw [hst] at he; simp_all

/-- 117.3c: acting keeps priority with the same player and resets the pass count. -/
theorem gact_keeps (p : PS) (x : Nat × Nat) :
    (gact p x).holder = p.holder ∧ (gact p x).passes = 0 ∧ (gact p x).s.stack = x :: p.s.stack :=
  ⟨rfl, rfl, rfl⟩

end CR.Gm
