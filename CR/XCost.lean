import CR.Casting
/-!
# 107.2 undetermined numbers, 107.3 X (standalone over Casting's Cost and pay)
(XValue.lean decides WHICH value X has, 107.3a/b/f/n; this module is what the value does to the cost)

A cost with X: a fixed Cost plus the number of {X} symbols. The game's casting (GameCast) has no
X yet, so this is a standalone machine on the same Cost/pay the cast uses (listed in GAPS 306).
-/
namespace CR.XCost
open CR

structure XCost where
  base : Cost
  xs : Nat          -- number of {X} symbols ({X}{X} = 2)

/-- 107.3a/107.3i: the cost with X announced as x: every {X} is x generic -/
def XCost.at (k : XCost) (x : Nat) : Cost := { k.base with generic := k.base.generic + k.xs * x }

/-- 107.2: a number that can't be determined is 0 -/
def num (v : Option Nat) : Nat := v.getD 0

/-- 107.3b: cast without paying its mana cost (nor an alternative cost with X): only X = 0 -/
def legalX (free : Bool) (x : Nat) : Bool := !free || x == 0

/-- 107.3g/202.3: the mana value of an X cost: the announced X on the stack, 0 anywhere else -/
def mv (k : XCost) (onStack : Bool) (x : Nat) : Nat :=
  (k.at (if onStack then x else 0)).colored.total + (k.at (if onStack then x else 0)).generic

theorem num_none : num none = 0 := rfl
theorem num_some (n : Nat) : num (some n) = n := rfl

/-- 107.3i: all instances of X have one value: each {X} adds the same x -/
theorem at_generic (k : XCost) (x : Nat) : (k.at x).generic = k.base.generic + k.xs * x := rfl
theorem at_colored (k : XCost) (x : Nat) : (k.at x).colored = k.base.colored := rfl

/-- 107.3a: X = 0 is the printed cost without the X symbols -/
theorem at_zero (k : XCost) : (k.at 0).generic = k.base.generic := by simp [XCost.at]

/-- each extra point of X costs exactly xs more mana -/
theorem at_succ (k : XCost) (x : Nat) : (k.at (x + 1)).generic = (k.at x).generic + k.xs := by
  simp [XCost.at, Nat.mul_succ, Nat.add_assoc]

/-- a larger X never makes the cost payable from a pool that could not pay the smaller one -/
theorem payable_mono (pool : Mana) (k : XCost) (x y : Nat) (hxy : x ≤ y)
    (h : (pay pool (k.at y)).isSome = true) : (pay pool (k.at x)).isSome = true := by
  rw [pay_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  have : k.xs * x ≤ k.xs * y := Nat.mul_le_mul_left _ hxy
  simp only [XCost.at] at h ⊢; omega

/-- 107.3b: a free cast has exactly one legal X, 0; a normal cast allows any X -/
theorem free_only_zero (x : Nat) : legalX true x = true ↔ x = 0 := by simp [legalX]
theorem paid_any (x : Nat) : legalX false x = true := rfl

/-- 107.3g: off the stack X is 0 whatever was or would be announced -/
theorem mv_off_stack (k : XCost) (x y : Nat) : mv k false x = mv k false y := rfl
theorem mv_off_stack_zero (k : XCost) (x : Nat) : mv k false x = k.base.colored.total + k.base.generic := by
  simp [mv, XCost.at]

/-- on the stack the announced X counts once per {X} -/
theorem mv_on_stack (k : XCost) (x : Nat) : mv k true x = k.base.colored.total + k.base.generic + k.xs * x := by
  simp [mv, XCost.at]; omega

end CR.XCost
