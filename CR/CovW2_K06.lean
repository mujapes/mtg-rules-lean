import CR.GameValidP3
/-!
# W2 K06: "[do something] unless [a player does something else]" (118.12a) on the loop's effects

The loop's choice effect `EffI.choose pl k imp d n feas opts` (608.2d): player pl picks option
`pickC` (their recorded pick for key k if it is possible now, else the first possible one, else d).
"X unless pl does Y" is written as that choice between not doing Y (option 0, always possible: then X
happens) and doing Y (option 1, offered only when Y can be done). Quantified over every game, player
and pair of effects.
-/
namespace CR.CovW2_K06
open CR CR.Gm CR.GameValid

/-- "x unless pl does y" (yOK: y can be done now) -/
def unlessE (pl k : Nat) (yOK : Game → Bool) (y x : EffI) : EffI :=
  .choose pl k false 0 2 (fun g n => n == 0 || (n == 1 && yOK g)) (fun n => if n = 1 then y else x)

/-- THEOREM (118.12a): "[do x] unless [pl does y]" means "pl may do y; if they don't, do x": the effect
does y exactly when pl chose to (pick 1) and y can be done now, and otherwise does x -/
theorem unless_means (pl k : Nat) (yOK : Game → Bool) (y x : EffI) (g : Game) :
    (unlessE pl k yOK y x).run g = if g.picks (pl, k) = 1 ∧ yOK g = true then y.run g else x.run g := by
  simp only [unlessE, EffI.run, pickC]
  by_cases h1 : g.picks (pl, k) = 1
  · by_cases hy : yOK g = true
    · simp [h1, hy]
    · have : yOK g = false := by simpa using hy
      simp [h1, this, List.range, List.range.loop, List.find?]
  · by_cases h0 : g.picks (pl, k) = 0
    · simp [h0]
    · have hlt : ¬ (g.picks (pl, k) < 2 ∧ (g.picks (pl, k) = 0 ∨ g.picks (pl, k) = 1 ∧ yOK g = true)) := by
        intro ⟨a, b⟩; rcases b with b | ⟨b, _⟩ <;> omega
      simp [h1, List.range, List.range.loop, List.find?]
      simp [show ¬ (g.picks (pl, k) < 2 ∧ g.picks (pl, k) = 0) by omega]

end CR.CovW2_K06
