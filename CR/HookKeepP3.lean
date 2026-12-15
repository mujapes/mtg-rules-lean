import CR.HookKeepP2
import CR.FcastRunP3
set_option linter.deprecated false
/-!
# R59 (GAPS 340): HK frame, stage 1 (the cast marks)

castMark (for every Rules, so also R57's snkR s R) keeps the hooks and only appends ext rows: the
ext 23 rows written at cast extend the old ones (prefix-monotone). fdIn (the marks plus Phyrexian
life, ext 2) keeps HK. General: all Rules, all games.
-/
namespace CR.HookKeepP3
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2

theorem cxMark_hk (rows : List (Nat × List Int)) (g : Game) : HK g (cxMark rows g) :=
  ⟨rfl, rfl, List.prefix_append _ _⟩

theorem gyMark_hk (x : Option (Nat × Nat × Bool)) (g : Game) : HK g (gyMark x g) := by
  cases x with
  | none => exact HK.refl _
  | some p =>
    obtain ⟨pl, i, ex⟩ := p
    refine ⟨rfl, rfl, ?_⟩
    show g.ext 23 <+: (gyMark (some (pl, i, ex)) g).ext 23
    simp [gyMark]

theorem fdMark_hk (R : Rules) (nm : Nat) (g : Game) : HK g (fdMark R nm g) := by
  unfold fdMark; split
  · split <;> wk_rfl
  · wk_rfl

theorem altMark_hk (a : Option Nat) (g : Game) : HK g (altMark a g) := by
  cases a <;> wk_rfl

/-- THEOREM: the cast marks keep the entry hooks and only append ext 23 rows (any Rules, incl. snkR) -/
theorem castMark_hk (R : Rules) (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (gx : Option (Nat × Nat × Bool)) : HK g (castMark R fd alt nm g sp ad gx) := by
  have h0 : HK g (if fd then fdMark R nm g else g) := by split; exact fdMark_hk _ _ _; exact HK.refl _
  exact ((((h0.trans (gyMark_hk _ _)).trans (altMark_hk _ _)).trans (XE.hk ⟨rfl, rfl, rfl⟩)).trans
    (XE.hk ⟨rfl, rfl, rfl⟩)).trans (cxMark_hk _ _)

theorem phyG_hk (pl n : Nat) (g : Game) : HK g (phyG pl n g) := by
  have hc : HK g (phyClr pl g) := by
    refine ⟨rfl, rfl, ?_⟩
    show g.ext 23 <+: (phyClr pl g).ext 23
    simp [phyClr, phyTag]
  unfold phyG; split
  · exact hc
  · apply hc.trans
    refine ⟨rfl, rfl, ?_⟩
    simp [phyMark, ReplGame.rTag, KwSneak.sneakTgtTag]

theorem fdIn_hk (R : Rules) (fd ok : Bool) (nm : Nat) (c : CS) (alt sp ad gx asp ph) :
    HK c.ps.s.g (fdIn R fd ok nm c alt sp ad gx asp ph).ps.s.g := by
  unfold fdIn; split
  · exact ((castMark_hk (assistCastRules R c asp) fd alt nm _ sp ad gx).trans
      (XE.hk ⟨rfl, rfl, rfl⟩)).trans (phyG_hk _ _ _)
  · exact HK.refl _

end CR.HookKeepP3
