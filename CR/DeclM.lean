import CR.GameValidStackP7
/-!
# R112: 508.1a / 509.1a on the machine's attack and block declarations (a LEAF)

The loop's `.attackAt`/`.t (.attack ..)` moves keep `GameValidStack.attackersOK ap as g` and its `.block`
move keeps `GameValidStack.blkDecl s B`; restating the standalone `CR.Attack`/`CR.Block` legality rules there.
-/
namespace CR.DeclM
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (508.1a): every creature the machine keeps as an attacker is an untapped creature the active
player controls on the battlefield, not summoning sick unless it has haste, without defender -/
theorem attacker_can_attack (ap : Nat) (as : List Nat) (g : Game) (a : Nat) (ha : a ∈ attackersOK ap as g) :
    a ∈ as ∧ ∃ o ∈ g.objs, o.p.id = a ∧ onBf o = true ∧ o.p.isCreature = true ∧ seatAllowed g ap o.p.ctrl = true ∧ o.p.tapped = false ∧
      (o.p.has SB.Flag.sick = false ∨ (kw6 g o).testBit SB.Flag.haste = true) ∧ (kw6 g o).testBit SB.Flag.defender = false ∧ o.p.hasType SB.CT.battle = false := by
  unfold attackersOK at ha
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
  refine ⟨h1, ?_⟩
  simp only [eligible, List.contains_iff_mem, List.mem_map, List.mem_filter] at h2
  obtain ⟨o, ⟨ho, hc⟩, rfl⟩ := h2
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
  exact ⟨o, ho, rfl, hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, by
    rcases hc.1.1.2 with h | h
    · left; simpa using h
    · right; exact h, hc.1.2, hc.2⟩

/-- THEOREM (509.1a): every block the machine keeps is by an untapped creature controlled by the player
the attacker attacks or their teammate in shared turns, blocking a declared attacker -/
theorem block_eligible (s : CC) (B : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ blkDecl s B) :
    p ∈ B ∧ ∃ d, blkDef s p.2 = some d ∧ p.1 ∈ blockersOf s.c.ps.s.g d ∧ p.2 ∈ s.atk := by
  unfold blkDecl menaceKeep at hp
  have h1 := (List.mem_filter.mp hp).1
  obtain ⟨hB, h2⟩ := List.mem_filter.mp h1
  simp only [Bool.and_eq_true, Option.any_eq_true] at h2
  obtain ⟨d, hd, he, _⟩ := h2.1
  simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at he
  obtain ⟨b, hb, a, ha, hba⟩ := he
  subst hba
  exact ⟨hB, d, hd, hb, ha⟩

/-- 509.1a: the loop cannot accept a battle as a declared blocker. -/
theorem declared_blocker_not_battle (s : CC) (B : List (Nat × Nat))
    (b : Nat × Nat) (h : b ∈ blkDecl s B) :
    ∃ o ∈ s.c.ps.s.g.objs, o.p.id = b.1 ∧ o.p.hasType SB.CT.battle = false := by
  obtain ⟨_, d, _, hb, _⟩ := block_eligible s B b h
  exact blocker_not_battle s.c.ps.s.g d b.1 hb

end CR.DeclM
