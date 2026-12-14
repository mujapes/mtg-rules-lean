import CR.Casting
/-!
# 118.5 zero costs, 118.7a-d cost reduction, on Casting's Cost/pay (the cost GameCast pays)

`Cost.redBy k r` reduces cost k by an amount of mana r (colored part per type, generic part):
each specific type is reduced as far as it goes, the excess of every type plus r's generic
amount comes off the generic part (118.7b-d); nothing goes below zero (118.7: "reduced to nothing" = {0}). A Phyrexian
reduction contributes its color and a snow reduction contributes generic
mana. Hybrid reductions choose a half before this operation.
-/
namespace CR.CostReduce
open CR

/-- per type: what remains after reducing a by b -/
def sub6 (a b : Mana) : Mana :=
  { w := a.w - b.w, u := a.u - b.u, b := a.b - b.b, r := a.r - b.r, g := a.g - b.g, c := a.c - b.c }

/-- per type: how far b exceeds a (the part that falls through to generic, 118.7b-d) -/
def over6 (a b : Mana) : Nat :=
  (b.w - a.w) + (b.u - a.u) + (b.b - a.b) + (b.r - a.r) + (b.g - a.g) + (b.c - a.c)

/-- 118.7: reduce cost k by the mana amount r -/
def _root_.CR.Cost.redBy (k r : Cost) : Cost :=
  let colors := r.colored.add r.phy
  { colored := sub6 k.colored colors
    generic := k.generic - (r.generic + r.snowS + over6 k.colored colors)
    snowS := k.snowS
    phy := k.phy }

def zeroCost : Cost := { colored := {}, generic := 0 }

/-- 118.7a: a generic reduction touches only the generic component -/
theorem generic_only (k : Cost) (n : Nat) :
    (k.redBy { colored := {}, generic := n }).colored = k.colored ∧
    (k.redBy { colored := {}, generic := n }).generic = k.generic - n := by
  simp [Cost.redBy, Mana.add, sub6, over6]

/-- 118.7b/c/d: each type is reduced as far as it goes, the excess of every type reduces the
generic component -/
theorem excess_to_generic (k r : Cost) :
    (k.redBy r).colored = sub6 k.colored (r.colored.add r.phy) ∧
    (k.redBy r).generic = k.generic - (r.generic + r.snowS + over6 k.colored (r.colored.add r.phy)) := ⟨rfl, rfl⟩

/-- 118.7b: reducing by n of a type the cost does not require (here colorless; every type is
the same computation) reduces the generic part by n -/
theorem absent_type (k : Cost) (n : Nat) (h : k.colored.c = 0) :
    (k.redBy { colored := { c := n }, generic := 0 }).colored = k.colored ∧
    (k.redBy { colored := { c := n }, generic := 0 }).generic = k.generic - n := by
  obtain ⟨⟨w, u, b, r, g, c⟩, gen⟩ := k
  simp only at h; subst h; simp [Cost.redBy, Mana.add, sub6, over6]

/-- 118.7c: a colored reduction larger than that color's component empties it and the
difference comes off generic (white shown; every color is the same computation) -/
theorem colored_overflow (k : Cost) (n : Nat) (h : k.colored.w ≤ n) :
    (k.redBy { colored := { w := n }, generic := 0 }).colored.w = 0 ∧
    (k.redBy { colored := { w := n }, generic := 0 }).generic = k.generic - (n - k.colored.w) := by
  simp [Cost.redBy, Mana.add, sub6, over6]; omega

/-- 118.7f: Phyrexian symbols in a reduction amount are mana of the
specified colors. The life-payment symbols of the cost are unchanged. -/
theorem phy_symbol_reduction (k : Cost) (symbols : Mana) :
    k.redBy { colored := {}, generic := 0, phy := symbols } =
      k.redBy { colored := symbols, generic := 0 } := by
  cases symbols
  simp [Cost.redBy, Mana.add]

/-- 118.7g: snow symbols in a reduction amount reduce generic mana. -/
theorem snow_symbol_reduction (k : Cost) (n : Nat) :
    k.redBy { colored := {}, generic := 0, snowS := n } =
      k.redBy { colored := {}, generic := n } := by
  simp [Cost.redBy]

/-- 118.7: a reduction never raises any component nor the total -/
theorem red_le (k r : Cost) :
    (k.redBy r).colored.w ≤ k.colored.w ∧ (k.redBy r).colored.u ≤ k.colored.u ∧
    (k.redBy r).colored.b ≤ k.colored.b ∧ (k.redBy r).colored.r ≤ k.colored.r ∧
    (k.redBy r).colored.g ≤ k.colored.g ∧ (k.redBy r).colored.c ≤ k.colored.c ∧
    (k.redBy r).generic ≤ k.generic := by
  simp only [Cost.redBy, sub6]; omega

theorem red_total_le (k r : Cost) :
    (k.redBy r).colored.total + (k.redBy r).generic ≤ k.colored.total + k.generic := by
  have := red_le k r; simp only [Mana.total]; omega

/-- 118.7: whatever pool pays a cost also pays any reduction of it -/
theorem red_still_payable (pool : Mana) (k r : Cost) (h : (pay pool k).isSome = true) :
    (pay pool (k.redBy r)).isSome = true := by
  rw [pay_iff] at h ⊢
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ht⟩ := h
  have hl := red_le k r; have htl := red_total_le k r; have hsn : (k.redBy r).snowS = k.snowS := rfl
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

/-- 118.7: a cost (with no {S} part, 107.4h R24: generic reductions never remove {S}) reduced to nothing is {0} -/
theorem reduced_to_zero (k : Cost) (hs : k.snowS = 0) (hp : k.phy = {}) :
    k.redBy { colored := k.colored, generic := k.generic } = zeroCost := by
  simp [Cost.redBy, Mana.add, sub6, over6, zeroCost, hs, hp]

/-- 118.5: {0} needs no resources: paying it always succeeds and leaves the pool as it was -/
theorem zero_pay (pool : Mana) : pay pool zeroCost = some pool := by
  simp [pay, zeroCost, spend, ofList]

/-- 118.5/118.5a: but it is still paid: the cast's commit step runs (with the unchanged pool);
paying is the player's action, not skipped -/
theorem zero_still_paid {σ : Type} (s : σ) (pool : Mana) (commit : σ → Mana → σ) :
    tryCast s pool zeroCost commit = commit s pool := by
  simp [tryCast, zero_pay]

end CR.CostReduce
