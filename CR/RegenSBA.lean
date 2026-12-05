import CR.SBA
import CR.Regen
/-!
# 704.5f vs 704.5g/h with regeneration
704.5f (toughness ≤ 0) puts into the graveyard: NOT destroy, so regeneration and
indestructible don't help. 704.5g/h (lethal damage / deathtouch) DESTROY: regeneration
shields apply (701.19a), indestructible stops it (702.12b).
-/
namespace CR.SB
open CR

inductive Out where | stays | graveyard | destroyed
deriving DecidableEq

/-- what the SBA check does to one creature -/
def sbaOut (o : Perm) : Out :=
  if o.tough ≤ 0 then .graveyard
  else if (decide (o.tough ≤ o.damage) || o.dt) && !o.has Flag.indestr then .destroyed
  else .stays

/-- then destruction goes through the regeneration replacement -/
def applyOut (o : Perm) (r : Regen.St) : Regen.St :=
  match sbaOut o with
  | .stays => r
  | .graveyard => { r with onBf := false }
  | .destroyed => Regen.destroy r

theorem zero_tough_no_regen (o : Perm) (r : Regen.St) (h : o.tough ≤ 0) : (applyOut o r).onBf = false := by
  simp [applyOut, sbaOut, h]

theorem lethal_shield_saves (o : Perm) (r : Regen.St) (ht : 0 < o.tough) (hl : o.tough ≤ o.damage)
    (hi : o.has Flag.indestr = false) (hn : r.noRegen = false) (hs : r.shields > 0) :
    (applyOut o r).onBf = r.onBf ∧ (applyOut o r).damage = 0 := by
  have : ¬ o.tough ≤ 0 := by omega
  have hd : sbaOut o = .destroyed := by unfold sbaOut; rw [if_neg this, hi]; simp [hl]
  simp only [applyOut, hd]; simp [Regen.destroy, hn, hs]

/-- consistent with the old SBA: graveyard/destroyed exactly when `dies` says the creature goes -/
theorem out_matches (o : Perm) : (sbaOut o ≠ .stays) ↔
    (decide (o.tough ≤ 0) || (decide (0 < o.tough) && (decide (o.tough ≤ o.damage) || o.dt) && !o.has Flag.indestr)) = true := by
  unfold sbaOut
  by_cases h : o.tough ≤ 0
  · simp [h]
  · have h' : 0 < o.tough := by omega
    simp only [h, h', if_false, decide_false, decide_true, Bool.false_or, Bool.true_and]
    split <;> simp_all
end CR.SB
