import CR.GameAttach
/-!
# W0 K18: Aura hosts on the machine's attach movers (attachG, attachPG, putOnto)
-/
namespace CR.CovW0_K18
open CR CR.Gm

/-- THEOREM (303.4i): an effect that puts an Aura onto the battlefield attached to something it
can't legally enchant, or to an undefined host, leaves the Aura where it was -/
theorem aura_stays (g : Game) (t h : Nat) (o : GO) (ho : findCard g t = some o) (ha : o.p.aura = true)
    (hl : ∀ hh, findBf g h = some hh → attachLegal (asNew g o) hh = false) :
    putOnto g t h = g := by
  unfold putOnto; rw [ho]
  cases hb : findBf g h with
  | none => simp [ha]
  | some hh =>
    change (if attachLegal (asNew g o) hh &&
      attachmentHostInRange g { (asNew g o).p with ctrl := entCtl g o .battlefield } hh.p then
        attachG (mvBf g t) g.fresh h else if o.p.aura then g else mvBf g t) = g
    simp [hl hh hb, ha]

/-- THEOREM (702.5d): an Aura that enchants a player can't be attached to a permanent, and only such
an Aura can be attached to a player -/
theorem player_aura (g : Game) (a t q : Nat) (o : GO) (hf : findBf g a = some o) :
    (o.p.aura = true → o.p.enchK = 4 → attachG g a t = g) ∧
    (o.p.enchK ≠ 4 → attachPG g a q = g) := by
  constructor
  · intro ha hk
    unfold attachG; rw [hf]; split
    · rename_i o2 h2 ho2 _
      cases ho2
      have : attachLegal o h2 = false := by simp [attachLegal, ha, hk]
      simp [this]
    · rfl
  · intro hk; unfold attachPG; rw [hf]; simp [attachPlayerLegal, hk]
end CR.CovW0_K18
