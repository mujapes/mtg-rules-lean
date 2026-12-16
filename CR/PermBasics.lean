import CR.GameEff
/-!
# Section 3 permanents on the game's damage primitive and SBA test (R20)

* 302.7 / 120.3e  damage to a creature (not a planeswalker, not a battle) is marked on it
  (hurt_creature); 302.4b the creature with lethal marked damage is destroyed by SBA (dies_lethal,
  704.5g; indestructible exempt, 702.12b) and 704.5f toughness 0 (dies_tough0)
* 306.8 / 120.3c  damage to a planeswalker removes that many loyalty counters and marks nothing
  unless it is also a creature (hurt_pw, hurt_pw_nomark); 306.9 / 704.5i loyalty 0 -> SBA
  (dies_loyalty0); together: damage at least its loyalty puts it into the graveyard (dies_after_pw_dmg)
* 310.6 / 120.3h  damage to a battle removes that many defense counters (hurt_battle);
  310.7 / 704.5v a Siege at defense 0 that is not the source of a pending trigger -> SBA
  (dies_defense0, dies_after_battle_dmg)
In this model every battle is a Siege (Perm.siege; 310.8 non-Siege battles: GAPS 311).
-/
namespace CR.PermBasics
open CR CR.Gm CR.SB

/-- 302.7/120.3e: damage marked on a creature that is no planeswalker or battle; counters untouched -/
theorem hurt_creature (n : Nat) (p : Perm) (hp : p.pw = false) (hs : p.siege = false) (hb : p.battleNS = false) :
    (hurt n p).damage = p.damage + n ∧ (hurt n p).loyalty = p.loyalty ∧ (hurt n p).defense = p.defense := by
  simp [hurt, damageMarks, hp, hs, hb]

/-- 306.8/120.3c: damage removes loyalty counters from a planeswalker -/
theorem hurt_pw (n : Nat) (p : Perm) (hp : p.pw = true) : (hurt n p).loyalty = p.loyalty - n := by
  simp [hurt, hp]

/-- 120.3c: damage to a noncreature planeswalker is not marked -/
theorem hurt_pw_nomark (n : Nat) (p : Perm) (hp : p.pw = true) (hc : p.creatureOrBattle = false)
    (ht : p.ctype.testBit SB.CT.creature = false) :
    (hurt n p).damage = p.damage := by
  cases hs : p.siege <;> cases hb : p.battleNS <;> simp [hurt, damageMarks, hp, hc, hs, hb, ht]

/-- 310.6/120.3h: damage removes defense counters from a battle -/
theorem hurt_battle (n : Nat) (p : Perm) (hs : p.siege = true) : (hurt n p).defense = p.defense - n := by
  simp [hurt, hs]

/-- 120.3h: damage to a battle that is no planeswalker is not marked -/
theorem hurt_battle_nomark (n : Nat) (p : Perm) (hs : p.siege = true) (ht : p.ctype.testBit SB.CT.creature = false) :
    (hurt n p).damage = p.damage := by
  simp [hurt, damageMarks, hs, ht]

/-- 302.4b/704.5g: a creature with toughness above 0 and lethal damage marked is put into the
graveyard by SBA unless it is indestructible -/
theorem dies_lethal (g : G) (o : Perm) (hc : o.isCreature = true) (ht : 0 < o.tough)
    (hd : o.tough ≤ (o.damage : Int)) (hi : o.has Flag.indestr = false)
    (hn : g.nodest o.id = false) : dies g o = true := by
  simp only [Perm.has] at hi; unfold dies; simp [hc, ht, hd, hi, hn]

/-- 704.5f: toughness 0 or less, indestructible or not -/
theorem dies_tough0 (g : G) (o : Perm) (hc : o.isCreature = true) (ht : o.tough ≤ 0) : dies g o = true := by
  unfold dies; simp [hc, ht]

/-- 306.9/704.5i -/
theorem dies_loyalty0 (g : G) (o : Perm) (hp : o.pw = true) (hl : o.loyalty = 0) : dies g o = true := by
  unfold dies; simp [hp, hl]

/-- 310.7/704.5v -/
theorem dies_defense0 (g : G) (o : Perm) (hs : o.siege = true) (hd : o.defense = 0)
    (hc : o.chapterPending = false) : dies g o = true := by
  unfold dies; simp [hs, hd, hc]

/-- 306.8 + 306.9: damage at least a planeswalker's loyalty puts it into the graveyard at the next SBA check -/
theorem dies_after_pw_dmg (g : G) (n : Nat) (o : Perm) (hp : o.pw = true) (hn : o.loyalty ≤ n) :
    dies g (hurt n o) = true :=
  dies_loyalty0 g _ (by simp [hurt, hp]) (by rw [hurt_pw n o hp]; omega)

/-- 310.6 + 310.7: damage at least a Siege's defense, with no pending trigger from it -/
theorem dies_after_battle_dmg (g : G) (n : Nat) (o : Perm) (hs : o.siege = true) (hn : o.defense ≤ n)
    (hc : o.chapterPending = false) : dies g (hurt n o) = true :=
  dies_defense0 g _ (by simp [hurt, hs]) (by rw [hurt_battle n o hs]; omega) (by simp [hurt, hc])

end CR.PermBasics
