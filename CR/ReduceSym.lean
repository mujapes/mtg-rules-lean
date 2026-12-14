import CR.CostReduce
/-!
# 118.7e-g reductions by hybrid / Phyrexian / snow symbols; 107.4a-d mana symbols in costs

Builds on CostReduce (`Cost.redBy`, 118.7a-d) and Casting (`Cost`, `pay`, the payment GameCast uses).
A reduction amount is written as mana symbols (`RSym`); each symbol becomes an amount of mana first,
then the 118.7 reduction applies. All statements are for every cost, pool and choice.

* 118.7e a hybrid symbol: the paying player chooses a half when the reduction applies (`ch`):
         a colored/colorless half reduces one mana of that type, a generic half its number in generic.
* 118.7f a Phyrexian symbol reduces one mana of its color (never "2 life": a reduction is mana).
* 118.7g snow symbols reduce that much generic mana.
* 107.4a/c a colored (or {C}) symbol in a cost is paid only with mana of its type.
* 107.4b generic in a cost is paid with any type.
* 107.4d {0}: a cost of nothing is paid with no resources.
-/
namespace CR.ReduceSym
open CR CR.CostReduce

/-- one mana of a type: 0 c, 1 w, 2 u, 3 b, 4 r, 5 g -/
def one : Nat → Mana
  | 0 => { c := 1 } | 1 => { w := 1 } | 2 => { u := 1 } | 3 => { b := 1 } | 4 => { r := 1 } | _ => { g := 1 }

/-- a half of a hybrid symbol: one mana of a type, or a generic number ({2/B}'s 2) -/
inductive Half where
  | ty (t : Nat) | gen (n : Nat)

/-- a mana symbol in a reduction amount -/
inductive RSym where
  | ty (t : Nat)            -- {W} ... {C}
  | gen (n : Nat)           -- {1}, {2}, ...
  | hyb (a b : Half)        -- 107.4e {W/U}, {2/B}, {C/W}
  | phy (t : Nat)           -- 107.4f {W/P}: Phyrexian of color t
  | snow                    -- 107.4h {S}

def Half.amt : Half → Cost
  | .ty t => { colored := one t, generic := 0 }
  | .gen n => { colored := {}, generic := n }

/-- the mana amount one symbol stands for, given the half chosen for a hybrid (true = first half) -/
def RSym.amt (first : Bool) : RSym → Cost
  | .ty t => { colored := one t, generic := 0 }
  | .gen n => { colored := {}, generic := n }
  | .hyb a b => if first then a.amt else b.amt      -- 118.7e
  | .phy t => { colored := one t, generic := 0 }     -- 118.7f
  | .snow => { colored := {}, generic := 1 }         -- 118.7g

/-- reduce k by the symbols in order; ch i = the half chosen for the i-th symbol (118.7e, 601.2f) -/
def reduce (ch : Nat → Bool) : Cost → List RSym → Nat → Cost
  | k, [], _ => k
  | k, s :: ss, i => reduce ch (k.redBy (s.amt (ch i))) ss (i + 1)

/-! ## 118.7e-g -/

/-- 118.7f: a Phyrexian symbol reduces exactly as the plain colored symbol of its color -/
theorem phy_as_colored (k : Cost) (t : Nat) (b : Bool) :
    k.redBy ((RSym.phy t).amt b) = k.redBy ((RSym.ty t).amt b) := rfl

/-- 118.7g: a snow symbol reduces exactly as {1} -/
theorem snow_as_generic (k : Cost) (b : Bool) : k.redBy (RSym.snow.amt b) = k.redBy ((RSym.gen 1).amt b) := rfl

/-- 118.7g: n snow symbols reduce n generic mana (and leave the colored part alone) -/
theorem snows (ch : Nat → Bool) : ∀ (n : Nat) (k : Cost) (i : Nat),
    reduce ch k (List.replicate n .snow) i = { colored := k.colored, generic := k.generic - n, snowS := k.snowS, phy := k.phy }
  | 0, k, _ => by simp [reduce]
  | n + 1, k, i => by
      simp only [List.replicate_succ, reduce]
      rw [snows ch n]
      simp [Cost.redBy, Mana.add, RSym.amt, sub6, over6]; omega

/-- 118.7e: the chosen half decides; choosing the colored half of {2/B} reduces one black -/
theorem hybrid_first (k : Cost) (a b : Half) : k.redBy ((RSym.hyb a b).amt true) = k.redBy a.amt := rfl
theorem hybrid_second (k : Cost) (a b : Half) : k.redBy ((RSym.hyb a b).amt false) = k.redBy b.amt := rfl

/-- 118.7e: a generic half reduces its number from the generic part only -/
theorem hybrid_generic_half (k : Cost) (n : Nat) (b : Half) :
    k.redBy ((RSym.hyb (.gen n) b).amt true) = { colored := k.colored, generic := k.generic - n, snowS := k.snowS, phy := k.phy } := by
  simp [Cost.redBy, Mana.add, RSym.amt, Half.amt, sub6, over6]

/-! ## 107.4 symbols in costs, on Casting.pay -/

/-- 107.4d: {0} is paid with no resources: paying nothing leaves the pool as it was -/
theorem zero_paid (pool : Mana) : pay pool { colored := {}, generic := 0 } = some pool := by
  simp [pay, spend, ofList, Mana.total]

/-- 107.4a/c: a white symbol cannot be paid without white mana -/
theorem colored_needs_type (pool : Mana) (n : Nat) (h : pool.w = 0) :
    pay pool { colored := { w := 1 }, generic := n } = none := by
  simp [pay, h]

/-- 107.4c: likewise {C} needs colorless mana -/
theorem colorless_needs_type (pool : Mana) (n : Nat) (h : pool.c = 0) :
    pay pool { colored := { c := 1 }, generic := n } = none := by
  simp [pay, h]

/-- 107.4b: generic is paid with any type: {N} is payable iff the pool holds N mana in total -/
theorem generic_any_type (pool : Mana) (n : Nat) :
    (pay pool { colored := {}, generic := n }).isSome = true ↔ n ≤ pool.total := by
  unfold pay; simp only [Nat.zero_le, and_self, if_true, Nat.sub_zero]
  split <;> simp_all [Mana.total] <;> omega

end CR.ReduceSym
