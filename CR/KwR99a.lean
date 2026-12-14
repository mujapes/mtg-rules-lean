import CR.BandingGame
set_option linter.deprecated false
/-!
# R99 BK: evasion, banding and trample rules on the combat machine's own moves

R99 hub (GameValidStackP7): the `.block` move keeps a declared pair only if every entry of the
evasion table `evTable` (one `EvKw` record per keyword: flag, side, allowed blockers; flags read
live from layer 6, `kwOn`) allows it, and drops the blocks of a menace attacker left with fewer
than two blockers; `prune` (506.4) removes a creature removed from combat from its band.

One general theorem (`block_evasion`): after the `.block` move, every block of an attacker that is
in no band passes every table entry. Each keyword rule below is that theorem plus its entry.
Attackers in a band are excluded: 702.22h extends a block on one member to the whole band.
-/
namespace CR.KwR99a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- a pair of the band extension whose attacker is in no band was declared -/
theorem extend_noband (bands : List (List Nat)) (P : List (Nat × Nat)) (b a : Nat)
    (h : (b, a) ∈ Band.extend bands P) (hn : ∀ band ∈ bands, a ∉ band) : (b, a) ∈ P := by
  simp only [Band.extend, List.mem_flatMap] at h
  obtain ⟨⟨b0, a0⟩, h0, hm⟩ := h
  split at hm
  · rename_i band hf
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at e
    exact absurd (e.2 ▸ hx) (hn band (List.mem_of_find?_eq_some hf))
  · simp only [List.mem_singleton] at hm; rw [hm]; exact h0

/-- the blocks after the `.block` move of an attacker in no band passed every evasion entry -/
theorem block_evPass (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) : evPass s.c.ps.s.g b a = true := by
  simp only [CMove.apply0] at hl
  have h1 := extend_noband _ _ b a (List.mem_filter.mp hl).1 hn
  simp only [blkDecl, menaceKeep] at h1
  have h2 := (List.mem_filter.mp (List.mem_filter.mp h1).1).2
  simp only [Bool.and_eq_true] at h2
  exact h2.2

/-- THE GENERAL THEOREM (509.1b, evasion kind): after the loop's `.block` move, for every game,
every block of an attacker in no band is allowed by every evasion table entry, read from the two
objects in the game -/
theorem block_evasion (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (r : EvKw) (hr : r ∈ evTable) : r.allows s.c.ps.s.g ao bo = true := by
  have h := block_evPass R ctr cpy dest tgt legal X dp B s b a hl hn
  simp only [evPass, ha, hb, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 r hr

/-- THEOREM (702.17b): after the loop's block move, an attacker with flying (live) in no band is
blocked only by creatures with flying or reach -/
theorem reach_flying (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.flying = true) :
    kwOn s.c.ps.s.g bo SB.Flag.flying = true ∨ kwOn s.c.ps.s.g bo SB.Flag.reach = true := by
  have h := block_evasion R ctr cpy dest tgt legal X dp B s b a hl hn ao bo ha hb evFlying (by simp [evTable])
  simp only [EvKw.allows, evFlying, Bool.false_eq_true, if_false, hf, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h

/-- THEOREM (702.13b): after the loop's block move, an attacker with intimidate in no band is
blocked only by artifact creatures or creatures sharing a colour with it (colours now, layer 5) -/
theorem intimidate_blocks (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.intim = true) :
    bo.p.hasType SB.CT.artifact = true ∨ (colNow s.c.ps.s.g bo.p &&& colNow s.c.ps.s.g ao.p) ≠ 0 := by
  have h := block_evasion R ctr cpy dest tgt legal X dp B s b a hl hn ao bo ha hb evIntim (by simp [evTable])
  simp only [EvKw.allows, evIntim, Bool.false_eq_true, if_false, hf, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne] at h
  exact h

/-- THEOREM (702.31b): after the loop's block move, an attacker with horsemanship in no band is
blocked only by creatures with horsemanship; a blocker's own horsemanship restricts nothing (the
table has no blocker-side horsemanship entry) -/
theorem horsemanship_blocks (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.horse = true) : kwOn s.c.ps.s.g bo SB.Flag.horse = true := by
  have h := block_evasion R ctr cpy dest tgt legal X dp B s b a hl hn ao bo ha hb evHorse (by simp [evTable])
  simpa [EvKw.allows, evHorse, hf] using h

/-- THEOREM (702.36b): after the loop's block move, an attacker with fear in no band is blocked
only by artifact creatures or black creatures (colour now) -/
theorem fear_blocks (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.fear = true) :
    bo.p.hasType SB.CT.artifact = true ∨ (colNow s.c.ps.s.g bo.p).testBit SB.Col.black = true := by
  have h := block_evasion R ctr cpy dest tgt legal X dp B s b a hl hn ao bo ha hb evFear (by simp [evTable])
  simp only [EvKw.allows, evFear, Bool.false_eq_true, if_false, hf, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h

/-- THEOREM (702.118b): after the loop's block move, an attacker with skulk in no band is not
blocked by a creature with greater power -/
theorem skulk_blocks (R ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (s : CC) (b a : Nat)
    (hl : (b, a) ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk)
    (hn : ∀ band ∈ s.bands, a ∉ band) (ao bo : GO)
    (ha : objById s.c.ps.s.g a = some ao) (hb : objById s.c.ps.s.g b = some bo)
    (hf : kwOn s.c.ps.s.g ao SB.Flag.skulk = true) : bo.p.power ≤ ao.p.power := by
  have h := block_evasion R ctr cpy dest tgt legal X dp B s b a hl hn ao bo ha hb evSkulk (by simp [evTable])
  simpa [EvKw.allows, evSkulk, hf] using h

/-! ## banding -/

/-- THEOREM (702.22f): after 506.4's removal from combat (the loop's `prune`), every member of
every band is still an attacking creature: a creature removed from combat is removed from its band -/
theorem band_pruned (s : CC) : ∀ band ∈ (prune s).bands, ∀ a ∈ band, a ∈ (prune s).atk := by
  intro band hb a ha
  simp only [prune, List.mem_map] at hb ⊢
  obtain ⟨b0, _, rfl⟩ := hb
  have := (List.mem_filter.mp ha).2
  simpa using this

/-- THEOREM (702.22e): once announced a band lasts for the rest of combat: no game move (casting,
resolving, any effect that removes banding), block or damage move changes the bands, and removal
from combat (prune) keeps every member still attacking -/
theorem band_lasts (R ctr cpy dest tgt legal X) (s : CC) :
    (∀ m : Move, (CMove.apply0 R ctr cpy dest tgt legal X (.t (.base m)) s).bands = s.bands) ∧
    (∀ dp B, (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).bands = s.bands) ∧
    (∀ dp asg, (CMove.apply0 R ctr cpy dest tgt legal X (.fight dp asg) s).bands = s.bands) ∧
    (∀ band ∈ s.bands, ∀ a ∈ band, a ∈ (prune s).atk → ∃ band' ∈ (prune s).bands, a ∈ band') := by
  refine ⟨fun m => by simp [CMove.apply0], fun dp B => by simp [CMove.apply0], fun dp asg => ?_, ?_⟩
  · simp only [CMove.apply0]; split <;> rfl
  · intro band hb a ha hp
    exact ⟨band.filter (prune s).atk.contains, by simp only [prune]; exact List.mem_map_of_mem hb,
      List.mem_filter.mpr ⟨ha, by simpa using hp⟩⟩

/-- THEOREM (702.22g): forming bands changes no object of the game, no attacker and no block:
the creatures in a band stay separate permanents with their own abilities -/
theorem band_separate (R ctr cpy dest tgt legal X) (ap : Nat) (bs : List (List Nat)) (s : CC) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).c = s.c ∧
    (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).atk = s.atk ∧
    (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).blk = s.blk := by
  simp [CMove.apply0]

/-- THEOREM (702.22d): after the loop's band move, all creatures of each band attack the same
player, planeswalker or battle -/
theorem band_same_target (R ctr cpy dest tgt legal X) (ap : Nat) (bs : List (List Nat)) (s : CC) :
    ∀ band ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).bands,
      ∀ a ∈ band, ∀ a' ∈ band, s.dfd a = s.dfd a' := by
  intro band hb a ha a' ha'
  have h := BandingGame.bands_ok R ctr cpy dest tgt legal X ap bs s band hb
  have e : (CMove.apply0 R ctr cpy dest tgt legal X (.band ap bs) s).dfd = s.dfd := by simp [CMove.apply0]
  rw [e] at h
  exact h.2.1 a ha a' ha'

/-! ## trample -/

/-- THEOREM (702.19f): the loop has no trample over planeswalkers, so in the damage the fight move
deals, damage to a player only ever comes from an attacker attacking that very player: an
attacker attacking a planeswalker (or battle) assigns none of its damage to the defending player -/
theorem pw_attacker_no_player (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt)
    (asg : List (Nat × Tgt × Nat)) (e : Nat × Tgt × Nat) (he : e ∈ fightAsg g ds atk blk dfd asg)
    (i : Nat) (hd : dfd e.1 = .pw i) (p : Nat) : e.2.1 ≠ .pl p := by
  intro hp
  unfold fightAsg at he
  split at he
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have h := (hc.1 e he).2
    obtain ⟨src, t, n⟩ := e
    simp only at hp hd; subst hp
    simp [combatLegal, hd] at h
  · simp at he

end CR.KwR99a
