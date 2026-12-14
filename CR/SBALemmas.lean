import CR.SBA
/-!
# SBA: consequences of the SBA loop for every game state (split out of SBA.lean)

Rules 704.5j/n/p/q/r and 702.12b (704.5k world_unique stays in SBA.lean: its in-proof `match` only lines up with `dies` inside that module). No module outside this one uses these theorems (checked by
name, Day 6), so editing them no longer rebuilds the ~140 modules that import CR.SBA.
-/

namespace CR.SB

/-- 704.5j: after the loop, one player controls at most one legend of each name
(any two distinct ones: the one not preferred by the player's choice `keep` would die). R20: named
legends only; nameless objects never share a name (201.2a), so the rule does not apply to them. -/
theorem legend_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (la : a.isLegendary = true) (lb : b.isLegendary = true) (hn : a.name = b.name) (hc : a.ctrl = b.ctrl)
    (hz : a.name ≠ 0) :
    before (sbaFix sys g) a b = false := by
  rw [← Bool.not_eq_true]
  intro hlt
  have := (List.all_eq_true.mp (settled g).2) b hb
  have hd : dies (sbaFix sys g) b = true := by
    unfold dies; have : (sbaFix sys g).bf.any (fun o' => o'.isLegendary && sameNmVia (sbaFix sys g).nameClass o'.name b.name && o'.ctrl == b.ctrl && before (sbaFix sys g) o' b) = true :=
      List.any_eq_true.mpr ⟨a, ha, by rw [hn] at hz; simp [sameNmVia, la, hn, hc, hlt, hz]⟩
    simp [lb, this]
  simp [hd] at this

/-- 704.5q: after the loop no permanent has both plus and minus counters. -/
theorem counters_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, both o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp [chg] at this; simp [this.1]

/-- 704.5n/p: after the loop no Equipment, Fortification, creature or battle is attached illegally. -/
theorem attach_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, unatt (sbaFix sys g) o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp only [chg, Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.1.2

/-- 704.5r: after the loop no permanent has more counters of a limited kind than its limit. -/
theorem cap_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, over o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp only [chg, Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.2

/-- 702.12b: lethal damage and deathtouch never kill an indestructible creature with
positive toughness (other SBA reasons — legend, world, Saga, loyalty, Siege, Aura — are untouched). -/
theorem indestr_survives_damage (g : G) (o : Perm) (hi : o.has Flag.indestr = true) (ht : 0 < o.tough)
    (hrest : (o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && before g o' o) = false)
    (hw : o.worldTs = none) (hs : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false)
    (hb : o.siege = false) (hbn : o.battleNS = false) :
    dies g o = false := by
  have : ¬ o.tough ≤ 0 := by omega
  simp only [Perm.has] at hi
  simp [dies, hi, this, hw, hs, hp, ha, ht, hb, hbn] at hrest ⊢; exact hrest

/-- 704.5f overrides indestructible: a creature with toughness 0 or less still goes. -/
theorem indestr_zero_dies (g : G) (o : Perm) (hc : o.isCreature = true) (ht : o.tough ≤ 0) : dies g o = true := by
  simp [dies, hc, ht]

/-- 704.5f/g are creature rules: a noncreature permanent (land, artifact, enchantment,
planeswalker, battle) never dies for its toughness or damage, whatever those fields hold -/
theorem noncreature_no_tough_death (g : G) (o : Perm) (hc : o.isCreature = false)
    (hrest : (o.isLegendary && g.bf.any fun o' => o'.isLegendary && sameNmVia g.nameClass o'.name o.name && o'.ctrl == o.ctrl && before g o' o) = false)
    (hw : o.worldTs = none) (hs : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false)
    (hb : o.siege = false) (hbn : o.battleNS = false) : dies g o = false := by
  simp [dies, hc, hw, hs, hp, ha, hb, hbn] at hrest ⊢; exact hrest

end CR.SB
