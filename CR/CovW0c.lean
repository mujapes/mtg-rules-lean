import CR.GameAttach
/-!
# W0c: rows unlocked by the W0c hub edit (attachLegal host types, fixd in every zone)
-/
namespace CR.CovW0c
open CR CR.Gm

/-- THEOREM (301.5): an Equipment can't become attached to anything that isn't a creature -/
theorem equip_needs_creature (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hn : o.p.aura = false) (he : o.p.subs.contains subEquipment = true) (hc : h.p.isCreature = false) :
    attachG g a t = g := by
  unfold attachG; rw [ho, hh]
  have he2 : subEquipment ∈ o.p.subs := by simpa using he
  have : attachLegal o h = false := by simp [attachLegal, hn, he2, hc]
  simp [this]

/-- THEOREM (301.6): a Fortification can't become attached to anything that isn't a land -/
theorem fortify_needs_land (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hn : o.p.aura = false) (hf : o.p.subs.contains subFortification = true) (hl : h.p.ctype.testBit SB.CT.land = false) :
    attachG g a t = g := by
  unfold attachG; rw [ho, hh]
  have hf2 : subFortification ∈ o.p.subs := by simpa using hf
  have : attachLegal o h = false := by simp [attachLegal, hn, hf2, hl]
  simp [this]

end CR.CovW0c
