/-!
# CR 608 — Resolving spells and abilities

* 608.2b  targets are rechecked; if all targets are now illegal, the spell or ability
          doesn't resolve (it is removed, none of its instructions happen). Otherwise
          it resolves, but illegal targets are not affected and can't perform actions
* 608.2c  the controller follows the instructions in the order written
* 101.3   any part of an instruction that's impossible to perform is ignored; the rest
          still happens
* 608.2n  (finish) an instant/sorcery goes to its owner's graveyard; an ability ceases
          to exist — modelled by the `finish` parameter

The state (`σ`), instructions (`ι`) and legality are parameters: this is the resolution
procedure for every spell and ability.
-/

namespace CR

structure ResSys (σ ι : Type) where
  legal  : σ → Nat → Bool                  -- is this target still legal (608.2b)
  exec   : σ → List Nat → ι → Option σ     -- one instruction with the live targets; none = impossible
  finish : σ → σ                           -- 608.2n

variable {σ ι : Type}

/-- 608.2c + 101.3: run the instructions in order, skipping impossible ones -/
def runSteps (R : ResSys σ ι) (live : List Nat) (s : σ) (steps : List ι) : σ :=
  steps.foldl (fun st i => (R.exec st live i).getD st) s

/-- 608.2b: resolve one object with its chosen targets -/
def resolveObj (R : ResSys σ ι) (s : σ) (targets : List Nat) (steps : List ι) : σ :=
  let live := targets.filter (R.legal s)
  if targets ≠ [] ∧ live = [] then R.finish s
  else R.finish (runSteps R live s steps)

/-! ## Theorems (all states, all spells and abilities) -/

/-- 608.2b: if it had targets and all are illegal, none of its instructions happen. -/
theorem fizzle (R : ResSys σ ι) (s : σ) (targets : List Nat) (steps : List ι)
    (hne : targets ≠ []) (hall : ∀ t ∈ targets, R.legal s t = false) :
    resolveObj R s targets steps = R.finish s := by
  have : targets.filter (R.legal s) = [] := List.filter_eq_nil_iff.mpr (by simpa using hall)
  simp [resolveObj, this, hne]

/-- 608.2b: instructions only ever see targets that are legal at resolution. -/
theorem live_legal (R : ResSys σ ι) (s : σ) (targets : List Nat) :
    ∀ t ∈ targets.filter (R.legal s), R.legal s t = true := by
  intro t ht; exact (List.mem_filter.mp ht).2

/-- 608.2b: an untargeted spell/ability always resolves its instructions. -/
theorem untargeted_runs (R : ResSys σ ι) (s : σ) (steps : List ι) :
    resolveObj R s [] steps = R.finish (runSteps R [] s steps) := by
  simp [resolveObj]

/-- 608.2c: instructions are followed in the order written — running `a` then `b` is
running `a ++ b`. -/
theorem steps_in_order (R : ResSys σ ι) (live : List Nat) (s : σ) (a b : List ι) :
    runSteps R live s (a ++ b) = runSteps R live (runSteps R live s a) b := by
  simp [runSteps, List.foldl_append]

/-- 101.3: an impossible instruction is ignored and the rest still happen — the result
is the same as if it were not there. -/
theorem impossible_skipped (R : ResSys σ ι) (live : List Nat) (s : σ) (a b : List ι) (i : ι)
    (h : R.exec (runSteps R live s a) live i = none) :
    runSteps R live s (a ++ i :: b) = runSteps R live s (a ++ b) := by
  rw [steps_in_order, steps_in_order]
  simp only [runSteps, List.foldl_cons] at h ⊢
  rw [h]; rfl

end CR
