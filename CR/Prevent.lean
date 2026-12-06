/-!
# 615 prevention effects, as ONE rule over a damage amount
Shield kinds:
* 615.7  amount shield "prevent the next N": eats up to N, remainder stays for later events
* 615.8  next-instance shield: prevents one whole damage event, then is used up
* 615.10 static "prevent N of that damage": every applicable event, never used up
* 615.12 "can't be prevented": shields still APPLY (extra effects happen, 615.12a once each) but
  prevent nothing and are not used up ("existing damage prevention shields won't be reduced")
Result: (damage dealt, prevented, updated shield).
-/
namespace CR.Prev

inductive Sh where
  | amount (n : Nat)
  | nextInst (used : Bool)
  | static (n : Nat)
deriving DecidableEq

def apply (unprev : Bool) (d : Nat) : Sh → Nat × Nat × Sh
  | .amount n => if unprev then (d, 0, .amount n) else (d - min n d, min n d, .amount (n - min n d))
  | .nextInst u => if unprev || u then (d, 0, .nextInst u) else (0, d, .nextInst true)
  | .static n => if unprev then (d, 0, .static n) else (d - min n d, min n d, .static n)

/-- dealt + prevented = original (prevention never creates damage) -/
theorem conserve (u : Bool) (d : Nat) (s : Sh) : (apply u d s).1 + (apply u d s).2.1 = d := by
  cases s <;> simp only [apply] <;> split <;> simp <;> omega

/-- unpreventable: full damage, shield unchanged (615.12) -/
theorem unprev_full (d : Nat) (s : Sh) : (apply true d s).1 = d ∧ (apply true d s).2.2 = s := by
  cases s <;> simp [apply]

/-- amount shields carry over: two events together prevent at most N -/
theorem amount_total (n d1 d2 : Nat) :
    let r1 := apply false d1 (.amount n); let r2 := apply false d2 r1.2.2
    r1.2.1 + r2.2.1 ≤ n := by
  simp only [apply]; simp; omega

/-- a next-instance shield prevents exactly one event -/
theorem next_once (d1 d2 : Nat) : (apply false d2 (apply false d1 (.nextInst false)).2.2).2.1 = 0 := by
  simp [apply]

/-- static shields never wear out -/
theorem static_stays (u : Bool) (n d : Nat) : (apply u d (.static n)).2.2 = .static n := by
  cases u <;> simp [apply]
end CR.Prev
