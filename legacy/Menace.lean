/-! Menace (702.111b, HOLES #216): "can't be blocked except by two or more creatures"
is a constraint on the WHOLE block declaration, not on each blocker.
Proved: no per-blocker test (a function of one blocker and the attacker) can decide
menace legality: a single blocker and that blocker plus another get the same local
answers for the shared blocker, yet only the second declaration is legal. -/

/-- declaration for one menace attacker: list of blocker ids -/
def menaceOK (bs : List Nat) : Bool := bs.length == 0 || bs.length ≥ 2

/-- a per-blocker rule: legal iff every blocker passes `t` -/
def perBlocker (t : Nat → Bool) (bs : List Nat) : Bool := bs.all t

theorem not_local : ¬ ∃ t : Nat → Bool, ∀ bs, perBlocker t bs = menaceOK bs := by
  intro ⟨t, h⟩
  have h1 := h [1]
  have h2 := h [1, 2]
  simp [perBlocker, menaceOK] at h1 h2
  exact absurd h2.1 (by simp [h1])
