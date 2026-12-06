/-!
# GAPS 222/243: the third kind of automatic action ("immediately, not a state-based action":
702.145 day/night + daybound/nightbound, 800.4c objects of a player who left)
Rule: after EVERY atomic event (also mid-resolution), apply immediate actions until none applies;
SBAs still wait for the priority check (704.3). `imm s = some s'` = one immediate action applies.
-/
namespace CR.Imm2
variable {S : Type}

def settle (imm : S → Option S) : Nat → S → S
  | 0, s => s
  | n + 1, s => match imm s with
    | some s' => settle imm n s'
    | none => s

/-- an atomic event during resolution: event, then immediate actions (no SBA here) -/
def atomic (imm : S → Option S) (fuel : Nat) (ev : S → S) (s : S) : S := settle imm fuel (ev s)

/-- a fixed point: nothing pending -> event's state passes through unchanged -/
theorem none_pending (imm : S → Option S) (n : Nat) (s : S) (h : imm s = none) : settle imm (n+1) s = s := by
  simp [settle, h]

/-- measure argument: if each action lowers a Nat measure, fuel = measure suffices to settle -/
theorem settles_by_measure (imm : S → Option S) (μ : S → Nat)
    (hdec : ∀ s s', imm s = some s' → μ s' < μ s) : ∀ n s, μ s < n → imm (settle imm n s) = none := by
  intro n; induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s h; simp only [settle]
    cases hi : imm s with
    | none => simpa using hi
    | some s' => exact ih s' (by have := hdec s s' hi; omega)
end CR.Imm2
