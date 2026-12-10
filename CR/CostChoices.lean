import CR.GameValidAllP4
/-!
# 118.8a, 118.8d, 118.9c, 202.4: additional and alternative costs on the loop's cast input (R34)

The cast input `FIn.castC` pays `costCast R fr nm alt adds` (GameValidAllP4.costA: the mana cost or the
chosen alternative cost, plus every chosen additional cost):
* 118.8a: any number of additional costs may be applied: each chosen one adds its cost (add_one);
  choosing none and no alternative cost pays exactly the mana cost (no_choice)
* 118.9c/118.8d/202.4: alternative and additional costs change only what the caster pays for that
  spell: the cost of every other card is untouched (other_card), and the Rules the cast runs with keep
  the card data's mana value and the spell's mana value (cast_keeps_mv): rules that ask for the mana
  cost / mana value still see the original
-/
namespace CR.CostChoices
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (118.9c, 118.8d): the choice changes the payment for that card only -/
theorem other_card (R : Rules) (fr : Bool) (nm : Nat) (alt : Option Nat) (adds : List Nat) (n : Nat) (h : n ≠ nm) :
    costCast R fr nm alt adds n = R.cost n := by
  unfold costCast costFree costA; split <;> simp [h]

/-- THEOREM (118.8a, 601.2f): no alternative and no additional cost chosen: the caster pays the mana cost -/
theorem no_choice (R : Rules) (nm : Nat) : costA R nm none [] nm = R.cost nm := by
  simp [costA]

/-- THEOREM (118.8a): each additional cost chosen adds its own cost to what is paid -/
theorem add_one (R : Rules) (nm : Nat) (alt : Option Nat) (adds : List Nat) (j : Nat) :
    costA R nm alt (adds ++ [j]) nm =
      costPlus (costA R nm alt adds nm) ((R.adds nm).getD j { colored := {}, generic := 0 }) := by
  simp [costA, List.foldl_append]

/-- THEOREM (118.9, 118.9c): an alternative cost replaces the mana cost as the base of the payment -/
theorem alt_base (R : Rules) (nm j : Nat) (c : Cost) (h : (R.alts nm)[j]? = some c) :
    costA R nm (some j) [] nm = c := by
  simp [costA, List.getD_eq_getElem?_getD, h]

/-- THEOREM (118.8d, 118.9c, 202.4): the Rules a cast runs with (any cost rule, any timing rule)
keep the mana value of every card and of every spell -/
theorem cast_keeps_mv (s : FC) (R : Rules) (c : Nat → Cost) (q : Nat → Bool) (nm x k : Nat) :
    (castR s { R with cost := c, sorc := q } nm x k).mv = R.mv ∧
    (castR s { R with cost := c, sorc := q } nm x k).smv = R.smv := ⟨rfl, rfl⟩

end CR.CostChoices
