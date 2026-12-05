/-! Immediate actions (HOLES #222/#243): "happens immediately and isn't a state-based
action" (702.145 day/night, 800.4c leaver's objects). Rules give no slot or order.
Perfected rule: after each atomic event, run pending immediate actions one at a time,
first pending in APNAP-ordered list, each clearing its own pending flag; then SBAs.
Proved: the loop terminates in at most (number of pending flags) steps and its
result is a function of the state (deterministic). -/

/-- pending flags in APNAP order -/
abbrev Pend := List Bool

def count : Pend → Nat
  | [] => 0
  | b :: r => (if b then 1 else 0) + count r

/-- perform the first pending action: clear its flag -/
def stepI : Pend → Option Pend
  | [] => none
  | true :: r => some (false :: r)
  | false :: r => (stepI r).map (false :: ·)

theorem step_dec : ∀ (p q : Pend), stepI p = some q → count q < count p
  | [], q, h => by simp [stepI] at h
  | true :: r, q, h => by simp [stepI] at h; subst h; simp [count]
  | false :: r, q, h => by
      simp [stepI] at h
      obtain ⟨q', hq', rfl⟩ := h
      have := step_dec r q' hq'; simp [count]; omega

/-- run to quiescence; well-founded on count -/
def runI (p : Pend) : Pend :=
  match h : stepI p with
  | none => p
  | some q => runI q
termination_by count p
decreasing_by exact step_dec p q h

theorem runI_done (p : Pend) : stepI (runI p) = none := by
  induction p using runI.induct with
  | case1 p h => rw [runI, h]; simp [h]
  | case2 p q h ih => rw [runI, h]; simp; exact ih

/-- determinism is by construction (runI is a function); stated for the record -/
theorem runI_det (p q : Pend) (h : p = q) : runI p = runI q := by rw [h]
