import CR.HookKeepP5
set_option linter.deprecated false
/-!
# R60 (GAPS 340): HK frame, stage 2 (entering a step)

entW (begin-step triggers, the draw through X.drawR, untap / phasing / cleanup / day-night) and
advStepX keep the hooks under DrawHK. General: all Rules, all positions.
-/
namespace CR.HookKeepP6
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP4 CR.HookKeepP5
open CR.FcastRun

/-- W4: card-data condition on the variant turn-based action (Rules.tba): ext 23 rows are only appended -/
def TbaHK (R : Rules) : Prop := ∀ pl (g : Game), g.ext KwSneak.sneakTgtTag <+: R.tba.e pl g KwSneak.sneakTgtTag

theorem tbaG_hk (R : Rules) (hT : TbaHK R) (p : TurnPos) (g : Game) : HK g (tbaG R p g) := by
  unfold tbaG; split
  · exact ⟨rfl, rfl, hT _ _⟩
  · exact HK.refl _

theorem entW_hk (R : Rules) (X : RCtx) (hX : DrawHK X) (hT : TbaHK R) (p : TurnPos) (s : WG) : WK s (entW R X p s) := by
  refine HK.trans (b := (entW0 R X p s).g) ?_ (XE.hk ⟨rfl, rfl, rfl⟩)
  show WK s (entW0 R X p s)
  unfold entW0; split
  · apply HK.trans (b := drawStepC X p.active s.g)
    · exact drawStepC_preserves X p.active s.g (HK s.g ·) (HK.refl _)
        (fun state seat h => h.trans (drawC_hk X hX seat state))
    · exact window_hk _ _ _ _
  · split
    · exact HK.refl _
    · have entered : HK s.g (enterPDN X p s.g) := by
        unfold enterPDN; split
        · rename_i isUntap
          let phased := phStep p.active s.g
          let copies := phasePrepare s.g.out phased
          let changed := dnEnter X p copies
          have prepare : XE phased copies := by
            exact ⟨phasePrepare_frame (·.entH) (fun _ _ _ => rfl) _ _,
              phasePrepare_frame (·.entJ) (fun _ _ _ => rfl) _ _,
              congrFun (phasePrepare_frame (·.ext) (fun _ _ _ => rfl) _ _) _⟩
          have phase : XE s.g phased := by
            exact ⟨rfl, rfl, rfl⟩
          have night : HK copies changed := by
            simp only [changed, dnEnter, isUntap, ite_true]
            refine ⟨rfl, rfl, ?_⟩
            rw [dnTf_ext_other _ _ _ _ (show KwSneak.sneakTgtTag ≠ StickerTrace.tag by decide)]
            exact List.prefix_refl _
          have untap : XE changed (untapPermanents p.active changed) := by
            refine ⟨rfl, rfl, ?_⟩
            simp [untapPermanents, show KwSneak.sneakTgtTag ≠ exertTag by decide]
          exact ((phase.hk.trans prepare.hk).trans night).trans untap.hk
        · apply XE.hk
          unfold enter
          split <;> first | exact ⟨rfl, rfl, rfl⟩ | (unfold drawG; split <;> first | exact ⟨rfl, rfl, rfl⟩ | (unfold drawEvG; split <;> exact ⟨rfl, rfl, rfl⟩))
      have lore : XE (enterPDN X p s.g) (loreG p (enterPDN X p s.g)) := by
        unfold loreG
        split <;> exact ⟨rfl, rfl, rfl⟩
      exact (entered.trans lore.hk).trans (tbaG_hk R hT p _)

theorem thenW_hk (R : Rules) (X : RCtx) (hX : DrawHK X) (p : TurnPos) (src : Option Nat) (s : WG) : WK s (thenW R X p src s) := by
  unfold thenW; split
  · exact HK.refl _
  · rename_i e he
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp he
    exact (run_hk e s.g (hX.2 _ _ _ hk)).trans (window_hk _ _ _ _)

theorem advStepX_hk (R : Rules) (X : RCtx) (hX : DrawHK X) (hT : TbaHK R) (a : Bool) (fs : FS) : WK fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · refine ⟨rfl, rfl, ?_⟩
    show _ <+: (ReplGame.skipWb _ _ _).ext 23
    unfold ReplGame.skipWb; dsimp only
    rw [if_neg (by decide)]
    rw [show ∀ tr (g : Game), (ReplGame.wbG tr g).ext 23 = g.ext 23 from fun tr g => by unfold ReplGame.wbG; split <;> simp [ReplGame.rTag]]
    exact List.prefix_refl _
  · have h1 := thenW_hk R X hX (pnext R a fs) (thenSrc (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g) { (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs) with g := ReplGame.clrSk (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g }
    exact HK.trans h1 (entW_hk R X hX hT (pnext R a fs) _)

end CR.HookKeepP6
