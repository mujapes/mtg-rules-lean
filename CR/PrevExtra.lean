import CR.Shields
/-!
# 615.5 / 615.12 / 615.12a prevention shields with an additional effect
A shield may carry an extra effect parameterised by the amount prevented (615.5); it happens
right after the event. With unpreventable damage, applicable shields still apply ONCE each
(615.12a): amount prevented 0, extra effect still happens (615.12).
The extra effect is data `Ex := Nat → E` (amount prevented ↦ effect); returned in shield order.
-/
namespace CR.PrevExtra
open CR.Prev

structure XSh (E : Type) where
  sh : Sh
  ex : Option (Nat → E)

/-- run in the chosen order; returns (dealt, prevented, shields, extra effects in order) -/
def run {E} (u : Bool) : Nat → List (XSh E) → Nat × Nat × List (XSh E) × List E
  | d, [] => (d, 0, [], [])
  | d, x :: xs =>
    let r := apply u d x.sh
    let t := run u r.1 xs
    (t.1, r.2.1 + t.2.1, ⟨r.2.2, x.ex⟩ :: t.2.2.1,
      (match x.ex with | some f => [f r.2.1] | none => []) ++ t.2.2.2)

/-- each shield with an extra effect yields exactly one effect: applied once (615.12a) -/
theorem extras_once {E} (u : Bool) (d : Nat) (xs : List (XSh E)) :
    (run u d xs).2.2.2.length = (xs.filter (·.ex.isSome)).length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => cases h : x.ex <;> simp [run, h, ih]

/-- 615.12: unpreventable damage still fires every extra effect, each with amount 0 -/
theorem unprev_extras {E} (d : Nat) (xs : List (XSh E)) :
    (run true d xs).2.2.2 = xs.filterMap (fun x => x.ex.map (· 0)) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have h := unprev_full d x.sh
    have h0 : (apply true d x.sh).2.1 = 0 := by cases x.sh <;> simp [apply]
    cases hx : x.ex <;> simp [run, hx, h.1, h0, ih]

/-- dealt + prevented = original, same as plain shields -/
theorem conserve {E} (u : Bool) (d : Nat) (xs : List (XSh E)) : (run u d xs).1 + (run u d xs).2.1 = d := by
  induction xs generalizing d with
  | nil => simp [run]
  | cons x xs ih => simp only [run]; have := ih (apply u d x.sh).1; have := Prev.conserve u d x.sh; omega
end CR.PrevExtra
