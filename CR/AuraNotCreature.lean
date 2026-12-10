import CR.SBAP3
/-!
# 303.4d, 310.10, 704.5p: creatures and battles can't be attached (R35; model bug found and fixed)

* 303.4d "An Aura that's also a creature can't enchant anything. If this occurs somehow, the Aura becomes
  unattached, then is put into its owner's graveyard."
* 310.10 "A battle can't be attached to players or permanents, even if it is also an Aura, Equipment, or
  Fortification. If a battle is somehow attached to a permanent, it becomes unattached."
* 704.5p "If a battle or creature is attached to an object or player, it becomes unattached and remains
  on the battlefield."
Before R35 the SBA check (SB.dies, Aura branch) left an Aura that is a creature or battle attached to a
legal host alone. Now (SBAP3, R35) such an Aura is put into its owner's graveyard; any other attached
creature or battle (Equipment, Fortification, or a permanent that is none of these) becomes unattached
and stays (SB.unatt / fixP, already so).
-/
namespace CR.AuraNotCreature
open CR CR.SB

/-- THEOREM (303.4d, 310.10): an Aura that is a creature or battle attached to an object dies in the SBA check -/
theorem aura_cb_dies (g : G) (o : Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : dies g o = true := by
  unfold dies; simp [ha, hat, hc]

/-- THEOREM (704.5p, 310.10): a creature or battle that is not an Aura and is attached becomes unattached -/
theorem cb_unattached (g : G) (o : Perm) (t : Nat) (ha : o.aura = false) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : unatt g o = true := by
  unfold unatt; simp [ha, hat, hc]

/-- THEOREM (704.5p "remains on the battlefield"): the fixed permanent is no longer attached -/
theorem cb_fixed (g : G) (o : Perm) (t : Nat) (ha : o.aura = false) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : (fixP g o).attached = none := by
  unfold fixP; rw [if_pos (cb_unattached g o t ha hat hc)]

/-- THEOREM (704.3, 303.4d/704.5p): the check applies whenever such a permanent is on the battlefield -/
theorem check_applies (g : G) (o : Perm) (t : Nat) (ho : o ∈ g.bf) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : applies g = true := by
  unfold applies
  cases ha : o.aura
  · have := cb_unattached g o t ha hat hc
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨o, ho, by simp [chg, this]⟩
  · have := aura_cb_dies g o t ha hat hc
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact Or.inl (Or.inr ⟨o, ho, this⟩)

end CR.AuraNotCreature
