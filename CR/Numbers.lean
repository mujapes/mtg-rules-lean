import CR.LifeGame
/-!
# 107.1 numbers: integers, negative results of effect calculations become 0

The Game keeps damage and counter amounts as Nat (107.1b: no negative damage, no negative
counters) and life as Int (107.1b: a total may be negative). `amt v` turns the result of an
effect's calculation into the amount used: 0 if negative (107.1b). The 107.1b exception
(setting a life total to a value) goes through LifeG.setTo, which takes any Int.
-/
namespace CR.Numbers
open CR CR.Gm CR.LifeG

/-- 107.1b: the amount an effect uses from a calculated value -/
def amt (v : Int) : Nat := v.toNat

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
    lifeG (setTo src g pl n) pl = n := setTo_total src g pl n h hv

end CR.Numbers
