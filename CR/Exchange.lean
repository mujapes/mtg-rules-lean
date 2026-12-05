/-!
# 701.12 exchange as ONE rule on values
* 701.12a all-or-nothing: if the entire exchange can't be done, none of it happens
* 701.12b control: same controller => nothing; else each gains the other's
* 701.12c/g life (and any number): each becomes the other's PREVIOUS value, as gain/loss events
`can` = whether every part can be done (e.g. both permanents still there, life change allowed).
-/
namespace CR.Exch

def swap {α} (f : Nat → α) (a b : Nat) : Nat → α :=
  fun x => if x = a then f b else if x = b then f a else f x

def exchange {α} (can : Bool) (f : Nat → α) (a b : Nat) : Nat → α := if can then swap f a b else f

theorem not_can {α} (f : Nat → α) (a b : Nat) : exchange false f a b = f := rfl

/-- each value becomes the other's previous value -/
theorem swap_a {α} (f : Nat → α) (a b : Nat) : swap f a b a = f b := by simp [swap]
theorem swap_b {α} (f : Nat → α) (a b : Nat) : swap f a b b = f a := by
  unfold swap; by_cases h : b = a <;> simp [h]

theorem swap_other {α} (f : Nat → α) (a b x : Nat) (ha : x ≠ a) (hb : x ≠ b) : swap f a b x = f x := by
  simp [swap, ha, hb]

/-- 701.12b: exchanging equal values (same controller / same life) changes nothing -/
theorem swap_same {α} (f : Nat → α) (a b : Nat) (h : f a = f b) : swap f a b = f := by
  funext x; unfold swap; split <;> (try split) <;> simp_all

/-- exchanging twice restores -/
theorem swap_swap {α} (f : Nat → α) (a b : Nat) : swap (swap f a b) a b = f := by
  funext x; unfold swap; by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : b = a <;> simp_all

/-- 701.12c life exchange as gain/loss amounts: delta for a = old b - old a -/
def lifeDelta (life : Nat → Int) (a b : Nat) : Int × Int := (life b - life a, life a - life b)

theorem lifeDelta_sum (life : Nat → Int) (a b : Nat) : (lifeDelta life a b).1 + (lifeDelta life a b).2 = 0 := by
  simp [lifeDelta]; omega
end CR.Exch
