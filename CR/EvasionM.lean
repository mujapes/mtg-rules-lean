import CR.GameValidStackP7
/-!
# R112: 702.9b/702.14c/702.16e/702.28b on the machine's block declaration (a LEAF)

Restates the standalone `CR.Evasion` rules on `GameValidStack.blkDecl`, the pairs the loop's `.block`
move keeps (`CMove.apply0`): each must pass `evOK` (landwalk, protection) and `evPass` (the evasion table).
-/
namespace CR.EvasionM
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem mem_blkDecl (s : CC) (B : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ blkDecl s B) :
    (∃ d, blkDef s p.2 = some d ∧
      declaredBlockEvasion s.c.ps.s.g d p.1 p.2 = true) ∧
    evPass s.c.ps.s.g p.1 p.2 = true := by
  unfold blkDecl menaceKeep at hp
  have h1 := (List.mem_filter.mp hp).1
  have h2 := (List.mem_filter.mp h1).2
  simp only [Bool.and_eq_true, Option.any_eq_true] at h2
  obtain ⟨d, hd, _, he⟩ := h2.1
  exact ⟨⟨d, hd, he⟩, h2.2⟩

theorem pass_entry (g : Game) (b a : Nat) (ao bo : GO) (ha : objById g a = some ao) (hb : objById g b = some bo)
    (h : evPass g b a = true) (r : EvKw) (hr : r ∈ evTable) : r.allows g ao bo = true := by
  simp only [evPass, ha, hb, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 r hr

/-- THEOREM (702.9b): a kept block on a flying attacker is by a creature with flying or reach -/
theorem flying_blocked_by (s : CC) (B) (p : Nat × Nat) (hp : p ∈ blkDecl s B) (ao bo : GO)
    (ha : objById s.c.ps.s.g p.2 = some ao) (hb : objById s.c.ps.s.g p.1 = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.flying = true) :
    kwOn s.c.ps.s.g bo SB.Flag.flying = true ∨ kwOn s.c.ps.s.g bo SB.Flag.reach = true := by
  have h := pass_entry _ _ _ ao bo ha hb (mem_blkDecl s B p hp).2 evFlying (by simp [evTable])
  simp [EvKw.allows, evFlying, hf] at h; simpa using h

/-- THEOREM (702.28b): a kept block pairs shadow with shadow and non-shadow with non-shadow -/
theorem shadow_matches (s : CC) (B) (p : Nat × Nat) (hp : p ∈ blkDecl s B) (ao bo : GO)
    (ha : objById s.c.ps.s.g p.2 = some ao) (hb : objById s.c.ps.s.g p.1 = some bo) :
    kwOn s.c.ps.s.g ao SB.Flag.shadow = kwOn s.c.ps.s.g bo SB.Flag.shadow := by
  have hA := pass_entry _ _ _ ao bo ha hb (mem_blkDecl s B p hp).2 evShadowA (by simp [evTable])
  have hB := pass_entry _ _ _ ao bo ha hb (mem_blkDecl s B p hp).2 evShadowB (by simp [evTable])
  simp only [EvKw.allows, evShadowA, evShadowB, Bool.or_eq_true, Bool.not_eq_true'] at hA hB
  cases h1 : kwOn s.c.ps.s.g ao SB.Flag.shadow <;> cases h2 : kwOn s.c.ps.s.g bo SB.Flag.shadow <;> simp_all

theorem evOK_parts (s : CC) (B) (p : Nat × Nat) (hp : p ∈ blkDecl s B) (ao bo : GO)
    (ha : objById s.c.ps.s.g p.2 = some ao) (hb : objById s.c.ps.s.g p.1 = some bo) :
    (∃ d, blkDef s p.2 = some d ∧
      walksVs s.c.ps.s.g ao (if teamTurns s.c.ps.s.g then d else bo.p.ctrl) = false) ∧
    protFrom s.c.ps.s.g ao bo.p = false := by
  obtain ⟨d, hd, h⟩ := (mem_blkDecl s B p hp).1
  have hw : (if teamTurns s.c.ps.s.g then some d else none).getD bo.p.ctrl =
      (if teamTurns s.c.ps.s.g then d else bo.p.ctrl) := by split <;> rfl
  simp only [declaredBlockEvasion, evOK, ha, hb, hw, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨⟨d, hd, h.1⟩, h.2⟩

/-- 702.14c / 805.10e: in shared turns, landwalk checks the specific defender of the attacker;
in ordinary turns it checks the blocking creature's controller. -/
theorem landwalk (s : CC) (B) (p : Nat × Nat) (hp : p ∈ blkDecl s B) (ao bo : GO)
    (ha : objById s.c.ps.s.g p.2 = some ao) (hb : objById s.c.ps.s.g p.1 = some bo) :
    ∃ d, blkDef s p.2 = some d ∧
      walksVs s.c.ps.s.g ao (if teamTurns s.c.ps.s.g then d else bo.p.ctrl) = false :=
  (evOK_parts s B p hp ao bo ha hb).1

/-- THEOREM (702.16e): an attacker is never kept blocked by a creature with a quality it has protection from -/
theorem protection_block (s : CC) (B) (p : Nat × Nat) (hp : p ∈ blkDecl s B) (ao bo : GO)
    (ha : objById s.c.ps.s.g p.2 = some ao) (hb : objById s.c.ps.s.g p.1 = some bo) :
    protFrom s.c.ps.s.g ao bo.p = false := (evOK_parts s B p hp ao bo ha hb).2

end CR.EvasionM
