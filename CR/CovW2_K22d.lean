import CR.CovW2_K22
/-!
# W2 K22: reductions that apply after the total cost is determined (delve, improvise)

The cast input hands the cast the cost `castR s R nm x k`: the total cost first (the base or alternative
cost and every additional cost chosen, Rules.cost as castC rebinds it; then X, costX), and the generic
reductions k LAST (redC: totalCost, never below zero). Delve and improvise are such reductions (card data
Rules.cred from the choices: one generic mana per card exiled / artifact tapped). Quantified over every
rules record, loop state, card and choice.
-/
namespace CR.CovW2_K22d
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- SCHEMA (601.2f): the cost the cast input charges is the total cost (alternative/additional costs and X
included) reduced by the generic reductions afterwards: only the generic part changes, by k at most -/
theorem reduction_after_total (s : FC) (R : Rules) (nm x k : Nat) (alt : Option Nat) (adds : List Nat) :
    let R' : Rules := { R with cost := costA R nm alt adds }
    (castR s R' nm x k).cost nm = { costX R' nm x nm with generic := (costX R' nm x nm).generic - k } ∧
    (costX R' nm x nm).colored = (costA R nm alt adds nm).colored ∧
    (costX R' nm x nm).generic = (costA R nm alt adds nm).generic + x * R.xs nm := by
  intro R'
  refine ⟨?_, ?_, ?_⟩
  · simp [castR, redC, totalCost]
  · simp [costX, R']
  · simp [costX, R']

/-- THEOREM (702.66b): delve is not an additional or alternative cost and applies only after the total
cost is determined: the cards exiled (n of them) reduce only the generic part of the total cost (with
the alternative and additional costs and X already in it), by n at most -/
theorem delve_after_total (s : FC) (R : Rules) (nm x : Nat) (alt : Option Nat) (adds : List Nat) (exiled : List Nat) :
    let R' : Rules := { R with cost := costA R nm alt adds }
    (castR s R' nm x exiled.length).cost nm = { costX R' nm x nm with generic := (costX R' nm x nm).generic - exiled.length } ∧
    (costX R' nm x nm).colored = (costA R nm alt adds nm).colored :=
  ⟨(reduction_after_total s R nm x exiled.length alt adds).1, (reduction_after_total s R nm x exiled.length alt adds).2.1⟩

/-- THEOREM (702.126b): improvise likewise: the artifacts tapped (n of them) pay generic mana of the total
cost determined first -/
theorem improvise_after_total (s : FC) (R : Rules) (nm x : Nat) (alt : Option Nat) (adds : List Nat) (tapped : List Nat) :
    let R' : Rules := { R with cost := costA R nm alt adds }
    (castR s R' nm x tapped.length).cost nm = { costX R' nm x nm with generic := (costX R' nm x nm).generic - tapped.length } ∧
    (costX R' nm x nm).colored = (costA R nm alt adds nm).colored :=
  ⟨(reduction_after_total s R nm x tapped.length alt adds).1, (reduction_after_total s R nm x tapped.length alt adds).2.1⟩

end CR.CovW2_K22d
