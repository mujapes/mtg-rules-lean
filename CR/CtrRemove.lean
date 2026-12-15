import CR.CtrKinds
/-!
# 122.1/122.1b removing counters of the Perm.ctrs kinds, on the real Game (R18, GAPS 306 R17 leftover)

R18 hub edit: the loop primitive `Prim.unctr t k n` (GameEff.prim) removes up to n counters of kind k
from permanent t (`remC`). The keyword-counter bit set `kwc` is recomputed from the count: the
keyword goes only when the LAST counter of that keyword kind goes (122.1b: a permanent with two
flying counters that loses one still has a flying counter, so it still has flying).
-/
namespace CR.CtrRemove
open CR CR.Gm CR.CtrKinds

theorem eraseN_count (k : Nat) : ∀ (n : Nat) (l : List Nat), (eraseN k n l).count k = l.count k - n
  | 0, l => rfl
  | n + 1, l => by
    simp only [eraseN]; rw [eraseN_count k n, List.count_erase_self]; omega

theorem eraseN_count_other (k j : Nat) (h : j ≠ k) : ∀ (n : Nat) (l : List Nat), (eraseN k n l).count j = l.count j
  | 0, l => rfl
  | n + 1, l => by
    simp only [eraseN]; rw [eraseN_count_other k j h n, List.count_erase_of_ne h]

/-- 122.1: removing n counters of kind k leaves max(count - n, 0) of that kind -/
theorem remC_count (k n : Nat) (p : SB.Perm) : count (remC k n p) k = count p k - n := by
  simp [count, remC, eraseN_count]

/-- and every other kind is untouched -/
theorem remC_count_other (k j n : Nat) (p : SB.Perm) (h : j ≠ k) : count (remC k n p) j = count p j := by
  simp [count, remC, eraseN_count_other k j h]

/-- 122.1b: while at least one counter of the kind is left, the keyword-counter bits are unchanged -/
theorem remC_kw_left (k n : Nat) (p : SB.Perm) (h : n < count p k) : (remC k n p).kwc = p.kwc := by
  have : (eraseN k n p.ctrs).count k ≠ 0 := by rw [eraseN_count]; simp [count] at h; omega
  simp [remC, this]

/-- 122.1b: removing the last keyword counter of keyword b removes the keyword (bit b off) -/
theorem remC_kw_last (b n : Nat) (p : SB.Perm) (h0 : 0 < count p (SB.CK.kw b)) (hn : count p (SB.CK.kw b) ≤ n) :
    (remC (SB.CK.kw b) n p).kwc.testBit b = false := by
  have e : SB.CK.kw b - SB.CK.kwBase = b := by simp [SB.CK.kw]
  have hz : (eraseN (SB.CK.kw b) n p.ctrs).count (SB.CK.kw b) = 0 := by rw [eraseN_count]; simp [count] at hn; omega
  have hk : SB.CK.kwBase ≤ SB.CK.kw b := by simp [SB.CK.kw]
  simp only [count] at h0
  unfold remC; dsimp only; rw [e]
  by_cases hb : p.kwc.testBit b = true
  · have hc : (decide (SB.CK.kwBase ≤ SB.CK.kw b) && decide (0 < List.count (SB.CK.kw b) p.ctrs) &&
        (List.count (SB.CK.kw b) (eraseN (SB.CK.kw b) n p.ctrs) == 0) && p.kwc.testBit b) = true := by
      simp [hk, h0, hz, hb]
    rw [if_pos hc, Nat.testBit_xor, Nat.testBit_two_pow_self, hb]; rfl
  · split
    · rename_i hc; simp at hb; simp [hb] at hc
    · simpa using hb

/-- removing keyword counters never touches the bit of another keyword -/
theorem remC_kw_other (k n b : Nat) (p : SB.Perm) (h : b ≠ k - SB.CK.kwBase) :
    (remC k n p).kwc.testBit b = p.kwc.testBit b := by
  unfold remC; dsimp only; split
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm h)]; simp
  · rfl

/-- 122.1b worked rule: two keyword counters of the same keyword, one removed: one is left, keyword kept -/
theorem two_minus_one (b : Nat) (p : SB.Perm) (h : count p (SB.CK.kw b) = 2) :
    count (remC (SB.CK.kw b) 1 p) (SB.CK.kw b) = 1 ∧ (remC (SB.CK.kw b) 1 p).kwc = p.kwc :=
  ⟨by rw [remC_count, h], remC_kw_left _ _ _ (by omega)⟩

/-- add then remove the same number: the count is back where it was -/
theorem add_remove (k n : Nat) (p : SB.Perm) : count (remC k n (addC k n p)) k = count p k := by
  rw [remC_count, addC_count]; omega

/-- a keyword counter added to a permanent without one and removed again: keyword bit back to before
when it was off (no other source of that bit) -/
theorem add_remove_kw (b n : Nat) (p : SB.Perm) (h0 : count p (SB.CK.kw b) = 0) (hn : 0 < n) :
    (remC (SB.CK.kw b) n (addC (SB.CK.kw b) n p)).kwc.testBit b = false :=
  remC_kw_last b n _ (by rw [addC_count]; omega) (by rw [addC_count]; omega)

/-! ## On the game -/

/-- 122.1: the primitive with nothing to remove (n = 0, or t has no such counter / is not on the
battlefield) changes nothing and is no event -/
theorem prim_unctr_none (src : Nat) (g : Game) (t k n : Nat) (h : n = 0 ∨ ctrsAt g t k = 0) :
    prim src g (.unctr t k n) = g := by simp [prim, h]

/-- otherwise it is remC on permanent t and records the quantity and kind removed -/
theorem prim_unctr (src : Nat) (g : Game) (t k n : Nat) (hn : n ≠ 0) (hc : ctrsAt g t k ≠ 0) :
    prim src g (.unctr t k n) = { onObj g t (fun o => { o with p := remC k n o.p }) with
      evs := g.evs ++ [.ctr t (-((min n (ctrsAt g t k) : Nat) : Int)), namedCounterRemoval g t k n] } := by
  simp [prim, hn, hc]

/-- the event's amount is never zero (122.1: the removal happened) -/
theorem unctr_event_pos (g : Game) (t k n : Nat) (hn : n ≠ 0) (hc : ctrsAt g t k ≠ 0) :
    0 < min n (ctrsAt g t k) := by omega

/-- removing counters never creates, destroys or moves an object (ids/zones and fresh kept) -/
theorem unctr_keeps (src : Nat) (g : Game) (t k n : Nat) :
    (prim src g (.unctr t k n)).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  (prim_keeps_ids src g (.unctr t k n)).1

end CR.CtrRemove
