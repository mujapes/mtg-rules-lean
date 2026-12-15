import CR.SBAP3

namespace CR.AuraNotCreature
open CR CR.SB

/-- A creature or battle detaches from a permanent even if it is an Aura. -/
theorem cb_unattached (g : G) (o : Perm) (t : Nat) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : unatt g o = true := by
  simp [unatt, hat, hc]

/-- A creature or battle also detaches from a player. -/
theorem cb_player_unattached (g : G) (o : Perm) (player : Nat)
    (host : o.attached = none) (attached : o.attachedPl = some player)
    (hc : o.creatureOrBattle = true) : unatt g o = true := by
  simp [unatt, host, attached, hc]

/-- Detaching removes both kinds of attachment without moving the object. -/
theorem cb_fixed (g : G) (o : Perm) (t : Nat) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : (fixP g o).attached = none ∧ (fixP g o).attachedPl = none := by
  simp [fixP, cb_unattached g o t hat hc]

/-- An Aura that survives the detach round has no host on the next check. -/
theorem aura_dies_after_detaching (g : G) (o : Perm) (aura : o.aura = true)
    (detached : unatt g o = true) : dies g (fixP g o) = true := by
  simp [dies, fixP, detached, annihilate, aura]

theorem check_applies (g : G) (o : Perm) (t : Nat) (ho : o ∈ g.bf) (hat : o.attached = some t)
    (hc : o.creatureOrBattle = true) : applies g = true := by
  simp only [applies, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨o, ho, by simp [chg, cb_unattached g o t hat hc]⟩

end CR.AuraNotCreature
