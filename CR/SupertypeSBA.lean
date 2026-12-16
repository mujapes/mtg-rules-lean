import CR.SBAP3
/-!
# 205.4d, 205.4f: which permanents the legend rule and the world rule reach (R36, on the loop's SBA check)

* 205.4d "Any permanent with the supertype 'legendary' is subject to the state-based action for legendary
  permanents, also called the 'legend rule' (see rule 704.5j)."
* 205.4f "Any permanent with the supertype 'world' is subject to the state-based action for world
  permanents, also called the 'world rule' (see rule 704.5k)."
On SB.dies (704.3 check): the legend clause reads Perm.legend, the world clause Perm.worldTs (the time the
permanent became a world permanent); a permanent without the supertype is never put away by them, one with
it is whenever the rule's condition holds.
-/
namespace CR.SupertypeSBA
open CR CR.SB

/-- the legend-rule clause of the SBA check (704.5j) -/
def legendOut (g : G) (o : Perm) : Bool :=
  o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && before g o' o

/-- THEOREM (205.4d): a legendary permanent the legend rule picks is put away by the SBA check -/
theorem legend_subject (g : G) (o : Perm) (h : legendOut g o = true) : dies g o = true := by
  unfold legendOut at h; unfold dies; rw [h]; simp

/-- THEOREM (205.4d "with the supertype legendary"): a nonlegendary permanent is not subject to it -/
theorem nonlegendary_exempt (g : G) (o : Perm) (h : o.isLegendary = false) : legendOut g o = false := by
  simp [legendOut, h]

/-- THEOREM (205.4f): a world permanent (it became one at t) with another world permanent that became one at
t or later is put away by the SBA check -/
theorem world_subject (g : G) (o : Perm) (t : Nat) (hw : o.worldTs = some t) (x : Perm) (hx : x ∈ g.bf)
    (hid : x.id ≠ o.id) (u : Nat) (hu : x.worldTs = some u) (htu : t ≤ u)
    (within : g.worldInRange o.ctrl x.ctrl = true) : dies g o = true := by
  unfold dies; simp only [hw, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, by simp [hid, hu, htu, within]⟩)))))

end CR.SupertypeSBA
