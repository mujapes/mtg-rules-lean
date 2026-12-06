/-!
# GAP 182 (702.59a): recover: trigger functions in the graveyard; pay -> hand, else -> exile.
# GAP 183 (702.61a-b): split second: while any split-second spell is on the stack, no casting and
no non-mana activated abilities; mana abilities, special actions, triggers still work.
# GAP 185 (702.64b): absorb N prevents N of EACH damage event from each source (no depleting shield).
# GAP 186 (702.65b): aura swap only if you OWN the Aura in hand... and the exchange is all-or-nothing.
-/
namespace CR.KwRecords5

-- 182
inductive Z | hand | exile | gy deriving DecidableEq
def recover (paid : Bool) : Z := if paid then .hand else .exile
theorem recover_leaves_gy (p : Bool) : recover p ≠ .gy := by cases p <;> simp [recover]

-- 183
inductive Act | cast | activate | manaAb | special | trigger deriving DecidableEq
def allowed (stackHasSplit : Bool) : Act → Bool
  | .cast | .activate => !stackHasSplit
  | _ => true
theorem split_locks (a : Act) (h : allowed true a = false) : a = .cast ∨ a = .activate := by
  cases a <;> simp [allowed] at *
theorem split_mana_ok : allowed true .manaAb = true ∧ allowed true .special = true ∧ allowed true .trigger = true :=
  ⟨rfl, rfl, rfl⟩
theorem no_split_free (a : Act) : allowed false a = true := by cases a <;> rfl

-- 185: each event (source, amount); absorb applies afresh to each
def absorb (n : Nat) (evs : List Nat) : List Nat := evs.map (· - n)
theorem absorb_each (n : Nat) (evs : List Nat) : (absorb n evs).length = evs.length := by simp [absorb]
theorem absorb_no_deplete (n a b : Nat) : absorb n [a, b] = [a - n, b - n] := rfl

-- 186: swap = both moves or none
def swap (ownsAura auraInHand onBf : Bool) : Bool := ownsAura && auraInHand && onBf
theorem swap_needs_owner (h b : Bool) : swap false h b = false := rfl

end CR.KwRecords5
