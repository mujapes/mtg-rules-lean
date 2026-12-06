import CR.Prevent
/-!
# 616.1 several prevention shields on one damage event
The affected player (or controller of the affected object) picks an order; each shield applies
once to the event (614.5), in that order, to whatever damage is still left.
-/
namespace CR.Shields
open CR.Prev

/-- run the event through shields in the chosen order: (dealt, prevented, updated shields) -/
def run (u : Bool) : Nat → List Sh → Nat × Nat × List Sh
  | d, [] => (d, 0, [])
  | d, s :: ss =>
    let r := apply u d s
    let t := run u r.1 ss
    (t.1, r.2.1 + t.2.1, r.2.2 :: t.2.2)

/-- whatever the order, dealt + prevented = original damage -/
theorem conserve (u : Bool) (d : Nat) (ss : List Sh) : (run u d ss).1 + (run u d ss).2.1 = d := by
  induction ss generalizing d with
  | nil => simp [run]
  | cons s ss ih =>
    simp only [run]; have h1 := ih (apply u d s).1; have h2 := Prev.conserve u d s; omega

/-- 615.12 unpreventable: full damage and every shield untouched, in any order -/
theorem unprev (d : Nat) (ss : List Sh) : run true d ss = (d, 0, ss) := by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih =>
    have h := Prev.unprev_full d s
    simp only [run, ih, h.1, h.2]; cases s <;> simp [apply]

/-- ORDER MATTERS (why 616.1 gives the choice): 3 damage, "prevent next 2" + next-instance shield.
    amount first keeps 0 of the amount shield and uses the instance shield;
    instance first keeps the amount shield whole. -/
example : run false 3 [.amount 2, .nextInst false] = (0, 3, [.amount 0, .nextInst true]) := by decide
example : run false 3 [.nextInst false, .amount 2] = (0, 3, [.nextInst true, .amount 2]) := by decide

/-- shield count never changes inside one event (used shields stay, marked used) -/
theorem length_same (u : Bool) (d : Nat) (ss : List Sh) : (run u d ss).2.2.length = ss.length := by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih => simp [run, ih]
end CR.Shields
