import CR.LifeGame
import CR.GameValidP3
/-!
# 107.1 numbers: integers, negative results of effect calculations become 0

The Game keeps damage and counter amounts as Nat (107.1b: no negative damage, no negative
counters) and life as Int (107.1b: a total may be negative). `amt v` turns the result of an
effect's calculation into the amount used: 0 if negative (107.1b). The 107.1b exception
(setting a life total to a value) goes through LifeG.setTo, which takes any Int.
-/
namespace CR.Numbers
open CR CR.Gm CR.LifeG CR.GameValid

/-- 107.1b: the amount an effect uses from a calculated value -/
def amt (v : Int) : Nat := v.toNat

inductive Rounding where
  | down
  | up

/-- 107.1a: for a positive denominator, round the quotient in the direction
specified by the effect. Euclidean division by a positive number rounds down. -/
def roundedQuotient (mode : Rounding) (numerator : Int) (divisor : { n : Nat // 0 < n }) : Int :=
  match mode with
  | .down => numerator / (divisor.val : Int)
  | .up => -((-numerator) / (divisor.val : Int))

theorem round_down_bounds (numerator : Int) (divisor : { n : Nat // 0 < n }) :
    let d : Int := divisor.val
    let r := roundedQuotient .down numerator divisor
    r * d ≤ numerator ∧ numerator < r * d + d := by
  dsimp only [roundedQuotient]
  have positive : (0 : Int) < divisor.val := by exact_mod_cast divisor.property
  have lower := Int.ediv_mul_le numerator (Int.ne_of_gt positive)
  have equation := Int.ediv_mul_add_emod numerator (divisor.val : Int)
  have upper := Int.emod_lt_of_pos numerator positive
  exact ⟨lower, by omega⟩

theorem round_up_bounds (numerator : Int) (divisor : { n : Nat // 0 < n }) :
    let d : Int := divisor.val
    let r := roundedQuotient .up numerator divisor
    r * d - d < numerator ∧ numerator ≤ r * d := by
  dsimp only [roundedQuotient]
  rw [Int.neg_mul]
  obtain ⟨lower, upper⟩ := round_down_bounds (-numerator) divisor
  dsimp only [roundedQuotient] at lower upper
  exact ⟨by omega, by omega⟩

/-- The effect reads the integer amount after rounding the calculation and
applying the usual clamp for negative effect amounts. -/
def roundedEffect (mode : Rounding) (divisor : { n : Nat // 0 < n })
    (numerator : Game → Int) (body : Nat → EffI) : EffI :=
  .look (fun g => amt (roundedQuotient mode (numerator g) divisor)) body

theorem roundedEffect_run (mode : Rounding) (divisor : { n : Nat // 0 < n })
    (numerator : Game → Int) (body : Nat → EffI) (g : Game) :
    (roundedEffect mode divisor numerator body).run g =
      (body (amt (roundedQuotient mode (numerator g) divisor))).run g := rfl

theorem amt_neg (v : Int) (h : v ≤ 0) : amt v = 0 := by simp [amt]; omega
theorem amt_nonneg (v : Int) (h : 0 ≤ v) : (amt v : Int) = v := by simp [amt]; omega

/-- 107.1b: a negative calculated amount of damage deals no damage and changes nothing -/
theorem neg_damage_nothing (src : Nat) (g : Game) (t pl : Nat) (c : Bool) (v : Int) (h : v ≤ 0) :
    prim src g (.dmg t (amt v)) = g ∧ prim src g (.dmgPl pl (amt v) c) = g := by
  rw [amt_neg v h]; simp [prim]

/-- 107.1b: a negative calculated life gain gains nothing (it is not a loss) -/
theorem neg_gain_nothing (src : Nat) (g : Game) (pl : Nat) (v : Int) (h : v ≤ 0) :
    prim src g (.life pl (amt v)) = g := by
  rw [amt_neg v h]; simp [prim]

/-- 107.1b: a life gain never lowers the total -/
theorem gain_never_lowers (src : Nat) (g : Game) (pl : Nat) (v : Int) (h : pl < g.pls.length) :
    lifeG g pl ≤ lifeG (prim src g (.life pl (amt v))) pl := by
  by_cases hv : liveP g pl
  · rw [life_adjusts src g pl _ h hv]; omega
  · simp [prim, hv]

/-- 107.1b exception: setting a life total to a specific value may set it below zero -/
theorem set_negative (src : Nat) (g : Game) (pl : Nat) (n : Int) (h : pl < g.pls.length) (hv : liveP g pl = true) (_ : n < 0) :
    lifeV (setTo src g pl n) pl = n := setTo_total src g pl n h hv

end CR.Numbers
