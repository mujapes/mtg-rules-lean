import CR.FightG
/-!
# 701.14d on the game: fight damage is non-combat damage (R89 audit: toy-model theorems of
R88 removed, see GAPS 364)
-/
namespace CR.Cov701a
open CR CR.Gm

/-- non-combat damage never uses the 120.3g toxic total -/
theorem results_noncombat_tox (src ctl tox tox' kind t n) :
    results src ctl tox false kind t n = results src ctl tox' false kind t n := by
  unfold results; split <;> rfl

theorem dealDmg_noncombat_tox (sp ctl tox tox' kind) (g : Game) (t : Tgt) (n : Nat) :
    dealDmg sp ctl tox false kind g t n = dealDmg sp ctl tox' false kind g t n := by
  unfold dealDmg; rw [results_noncombat_tox sp ctl tox tox']

/-- 701.14d: the damage dealt when creatures fight is not combat damage: on every game the
fight result is independent of combat-only damage results (toxic, 120.3g) -/
theorem fight_not_combat (ctlOf : Nat → Nat) (tox tox' : Nat → Nat) (kind) (g : Game) (a b : Nat) :
    fightG ctlOf tox kind g a b = fightG ctlOf tox' kind g a b := by
  unfold fightG; split
  · rw [dealDmg_noncombat_tox _ _ (tox a) (tox' a), dealDmg_noncombat_tox _ _ (tox b) (tox' b)]
  · rfl
end CR.Cov701a
