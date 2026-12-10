import CR.SBAP3
/-!
# 208.3, 208.3a: a noncreature permanent has no power or toughness (R36, on the loop's SBA check)

* 208.3 "A noncreature permanent has no power or toughness, even if it's a card with a power and toughness
  printed on it (such as a Vehicle)."
* 208.3a "If an effect would be created that sets the base power and/or toughness of a noncreature
  permanent, or otherwise modifies its power and/or toughness, that effect is created even though it doesn't
  do anything unless that permanent becomes a creature."
On the loop a permanent carries its (printed or layered) toughness, damage and deathtouch mark in SB.Perm
whatever its types; the theorems say that for a noncreature permanent none of them matters to the 704.3
check: changing them (an effect "created that doesn't do anything") changes no SBA verdict.
-/
namespace CR.NoncreaturePT
open CR CR.SB

/-- THEOREM (208.3/208.3a): for a noncreature permanent the SBA verdict does not depend on its toughness,
damage or deathtouch mark -/
theorem dies_ignores_pt (g : G) (o : Perm) (hc : o.isCreature = false) (t : Int) (d : Nat) (dt : Bool) :
    dies g { o with tough := t, damage := d, dt := dt } = dies g o := by
  have hc' : ({ o with tough := t, damage := d, dt := dt } : Perm).isCreature = false := hc
  unfold dies
  simp only [hc, hc', Bool.false_and, Bool.false_or]
  rfl

/-- THEOREM (208.3): a noncreature permanent with toughness 0 or less, or with lethal damage marked, is not
put away for it: the verdict is that of the same permanent with toughness 1 and no damage -/
theorem zero_toughness_noncreature (g : G) (o : Perm) (hc : o.isCreature = false) :
    dies g o = dies g { o with tough := 1, damage := 0, dt := false } :=
  (dies_ignores_pt g o hc 1 0 false).symm

end CR.NoncreaturePT
