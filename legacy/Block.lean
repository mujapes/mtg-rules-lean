/-! Hole 57: 506.4c vs 509.1a, existing rules vs perfected rule.
Existing:
  509.1a  a creature may be declared as blocker of attacker A only if A is attacking
          the blocking player, a planeswalker they control, or a battle they protect.
  506.4c  an attacker removed from what it attacks (target = none) "may be blocked".
We model both as predicates and show they disagree: there is a situation where
506.4c says "blockable" and 509.1a says "no player can block it". -/

inductive Target where
  | player (p : Nat)
  | walker (owner : Nat)       -- planeswalker controlled by `owner`
  | battle (protector : Nat)
  | none                       -- removed (506.4c)
deriving DecidableEq

/-- 509.1a: may player `d` block an attacker attacking `t`? -/
def canBlock509 (d : Nat) : Target → Bool
  | .player p => p == d
  | .walker o => o == d
  | .battle q => q == d
  | .none     => false

/-- 506.4c: the target-less attacker "may be blocked" (by someone). -/
def blockable506 : Target → Bool
  | .none => true
  | _     => true

/-- The contradiction: for the removed attacker, 506.4c asserts blockable, yet
    509.1a lets NO player block it. -/
theorem rules_conflict : blockable506 .none = true ∧ ∀ d, canBlock509 d .none = false :=
  ⟨rfl, fun _ => rfl⟩

/-! Perfected rule (REWORDS 57): the attacker remembers whom it was attacking
(`was`); the player it was attacking / the controller or protector can block it. -/
def canBlockNew (d : Nat) (was : Target) : Target → Bool
  | .none => canBlock509 d was
  | t     => canBlock509 d t

/-- Refinement: wherever the old rule 509.1a is defined (target ≠ none), the new
    rule gives the same answer. -/
theorem refines (d : Nat) (was t : Target) (h : t ≠ .none) :
    canBlockNew d was t = canBlock509 d t := by
  cases t <;> simp_all [canBlockNew]

/-- Consistency: under the new rule a removed attacker that was attacking a
    player is blockable by exactly that player. -/
theorem consistent (p : Nat) : canBlockNew p (.player p) .none = true := by
  simp [canBlockNew, canBlock509]
