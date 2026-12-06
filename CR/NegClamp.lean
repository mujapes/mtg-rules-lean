/-!
# GAP 20 (107.1b): negative intermediate results are 0, except doubling/tripling/setting life or P/T
Engine decision: clamp = default for every computed quantity; the exception is a closed list
(op ∈ {double, triple, set}) × (target ∈ {life, power, toughness}). Anything else clamps.
-/
namespace CR.NegClamp

inductive Op | double | triple | set | other
inductive Target | life | power | toughness | other

def exempt : Op → Target → Bool
  | .other, _ | _, .other => false
  | _, _ => true

def result (op : Op) (t : Target) (x : Int) : Int := if exempt op t then x else max x 0

theorem clamps_default (x : Int) : result .other .life x ≥ 0 := by
  simp [result, exempt]; omega
theorem loyalty_clamps (op : Op) (x : Int) : result op .other x ≥ 0 := by
  cases op <;> simp [result, exempt] <;> omega
/-- doubling a negative power keeps it negative (Fendeep-style -2 -> -4) -/
theorem double_power_neg : result .double .power (-4) = -4 := rfl

end CR.NegClamp
