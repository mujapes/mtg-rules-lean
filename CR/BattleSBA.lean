import CR.SBAP3
/-!
# 122.1g / 704.5v / 310.1: non-Siege battles (R85, GAPS 349)

A battle is the card type (`Perm.siege || Perm.battleNS`); Siege is only its subtype. A non-Siege battle
with 0 defense goes to its owner's graveyard at the next SBA check, pending trigger or not (122.1g);
a Siege waits for its pending trigger (704.5v). Siege-only rules (310.11 protector, 704.5w) are unchanged.
-/
namespace CR.BattleSBA
open CR CR.SB

/-- 704.5v: a non-Siege battle with 0 defense dies -/
theorem nonsiege_zero_defense (g : G) (o : Perm) (hb : o.battleNS = true) (hd : o.defense = 0) :
    dies g o = true := by
  unfold dies; simp [hb, hd]

/-- ... so the SBA check applies and removes it from the battlefield list -/
theorem nonsiege_zero_defense_removed (g : G) (o : Perm) (ho : o ∈ g.bf) (hb : o.battleNS = true)
    (hd : o.defense = 0) :
    applies g = true ∧ o ∉ (g.bf.filter fun x => !dies g x) := by
  have h := nonsiege_zero_defense g o hb hd
  refine ⟨?_, ?_⟩
  · simp only [applies, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inr ⟨o, ho, h⟩)
  · simp [h]

/-- with defense > 0 a plain non-Siege battle (no other SBA reason) stays -/
theorem nonsiege_defense_stays (g : G) (o : Perm) (hs : o.siege = false) (hd : 0 < o.defense)
    (hcr : o.creatureOrBattle = false) (hl : o.isLegendary = false) (hw : o.worldTs = none)
    (hsa : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false) : dies g o = false := by
  have : o.defense ≠ 0 := by omega
  unfold dies; simp [Perm.isCreature, hs, this, hcr, hl, hw, hsa, hp, ha]

/-- a Siege keeps its old 704.5v behaviour (battleNS is irrelevant for it) -/
theorem siege_unchanged (g : G) (o : Perm) (hs : o.siege = true) (hd : o.defense = 0)
    (hc : o.chapterPending = false) : dies g o = true := by
  unfold dies; simp [hs, hd, hc]

/-- 704.5v against 122.1g: a plain Siege (no other SBA reason, an opponent exists) that is the source of
a pending trigger stays at 0 defense; the same permanent as a non-Siege battle would go -/
theorem siege_pending_stays (g : G) (o : Perm) (hs : o.siege = true) (hn : o.battleNS = false)
    (hc : o.chapterPending = true) (ho : hasOpp g o.ctrl = true)
    (hl : o.isLegendary = false) (hw : o.worldTs = none)
    (hsa : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false) : dies g o = false := by
  unfold dies; simp [Perm.isCreature, hs, hn, hc, ho, hl, hw, hsa, hp, ha]

/-- 310.1/205.2a: a non-Siege battle has the card type battle, and is a creature only if it is also one -/
theorem nonsiege_types (o : Perm) (hb : o.battleNS = true) :
    o.hasType CT.battle = true ∧ o.hasType CT.creature = (o.creatureOrBattle && !o.siege) := by
  simp [Perm.hasType, Perm.isCreature, hb, CT.battle, CT.creature, CT.planeswalker]

end CR.BattleSBA
