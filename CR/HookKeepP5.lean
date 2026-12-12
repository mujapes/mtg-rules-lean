import CR.ReplHK
import CR.HookKeepP4
set_option linter.deprecated false
/-!
# R60 (GAPS 340): HK frame, stage 2 (targeted moves, combat loop, turn flow)

tmove / applyT / tplayT, cmove / cplay, entW / advStepX, settleC, landC keep the hooks when the
effect table satisfies HKD and the draw replacement X.drawR only yields HKD effects (DrawHK).
General: all Rules, all states.
-/
namespace CR.HookKeepP5
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP4
open CR.FcastRun

syntax "hkg" : tactic
macro_rules | `(tactic| hkg) => `(tactic| first | exact HK.refl _ | exact XE.hk ⟨rfl, rfl, rfl⟩ | (split <;> hkg))

/-- card-data condition on the draw replacement: every effect it yields keeps the hooks -/
def DrawHK (X : RCtx) : Prop := ∀ g ap e, X.drawR g ap = some e → HKD e

theorem drawC_hk (X : RCtx) (hX : DrawHK X) (ap : Nat) (g : Game) : HK g (drawC X ap g) := by
  unfold drawC; split
  · rename_i e he; exact run_hk e g (hX g ap e he)
  · unfold drawG; split
    · exact XE.hk ⟨rfl, rfl, rfl⟩
    · unfold drawEvG; hkg

theorem skipX_hk (R : Rules) (s : FC) (X : RCtx) (hX : DrawHK X) : DrawHK (skipX R s X) := by
  unfold skipX; split
  · intro g ap e he; simp only [Option.some.injEq] at he; subst he; trivial
  · exact ReplKeep.drawWith_all HKD _ hX (fun ap => ReplKeep.replT_HKD _ trivial)

theorem primD_xe (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) : XE g (primD sp src g q) := by
  have hp := fun g q => prim_xe src g q
  cases q with
  | dmg t n =>
    simp only [primD]; split
    · exact XE.refl _
    · split
      · refine XE.trans ?_ (hp _ _); exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  | dmgPl pl n cmb =>
    simp only [primD]; split
    · exact XE.refl _
    · have h1 : XE g (if sp.has Flag.infect then
          { g with pls := cdmPls g src pl n cmb (g.pls.modify pl (fun q => { q with poison := q.poison + n })), evs := g.evs ++ [.dmgPl src pl n cmb] }
          else prim src g (.dmgPl pl n cmb)) := by
        split
        · exact ⟨rfl, rfl, rfl⟩
        · exact hp _ _
      have h2 := h1.trans ((show ∀ g', XE g' (toxG sp pl cmb g') from fun g' => by unfold toxG; split <;> exact ⟨rfl, rfl, rfl⟩) _)
      split
      · exact h2.trans (hp _ _)
      · exact h2
  | _ => simp only [primD]; exact hp _ _

theorem wbG_hk (tr : List (Nat × Nat × Nat)) (g : Game) : HK g (wbG tr g) :=
  ⟨(wbG_hooks tr g).1, (wbG_hooks tr g).2.1, by
    rw [wbG_ext_other tr g _ (by simp [KwSneak.sneakTgtTag, repTag])]; exact List.prefix_refl _⟩

/-- W1: the replacement write-back changes only ext tag 40, so the combat damage step keeps HK (no longer XE) -/
theorem primRD_hk (sp pick rs src) (g : Game) (q : Prim) : HK g (primRD sp pick rs src g q) := by
  unfold primRD; split
  · exact HK.refl g
  · split
    · exact wbG_hk _ g
    · exact (wbG_hk _ g).trans (primD_xe _ _ _ _).hk

theorem primGR_hk (sp pick rs src) (g : Game) (q : Prim) : HK g (ReplDmg.primGR sp pick rs src g q) := by
  have hw : ∀ s q off tr, HK g (ReplDmg.wbB s q off tr g) := by
    intro s q off tr; obtain ⟨e, ev, he⟩ := ReplDmg.wbB_eq s q off tr g
    refine ⟨by rw [he], by rw [he], ?_⟩
    rw [ReplDmg.wbB_ext s q off tr g _ (by simp [KwSneak.sneakTgtTag, ReplGame.rTag]) (by simp [KwSneak.sneakTgtTag, repTag])]
    exact List.prefix_refl _
  unfold ReplDmg.primGR; split
  · exact primRD_hk _ _ _ _ _ _
  · split
    · exact HK.refl g
    · split
      · exact hw _ _ _ _
      · exact (hw _ _ _ _).trans (primD_xe _ _ _ _).hk

theorem foldl_hk' {α : Type} (f : Game → α → Game) (hf : ∀ g a, HK g (f g a)) :
    ∀ (l : List α) (g : Game), HK g (l.foldl f g)
  | [], g => HK.refl g
  | a :: l, g => (hf g a).trans (foldl_hk' f hf l (f g a))

theorem damageStepR_hk (X : RCtx) (g : Game) (ds asg) : HK g (damageStepR X g ds asg) :=
  foldl_hk' _ (fun h a => primGR_hk _ _ _ _ h _) _ g

theorem tmove_hk(R : Rules) (hR : ∀ y, HKD (R.eff y)) (m : TMove) (c : CS) : WK c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => exact move_hk R hR m c
  | check k active => exact window_hk R.abil k active _
  | damage ds asg => exact (runPrims_xe _ _ _).hk
  | _ => hkg

theorem payE_hk (pl : Nat) (e : EffI) (g : Game) (he : PayE pl e) : HK g (e.run g) := by
  rcases he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨si, rfl⟩
  · exact (runPrims_xe _ _ _).hk
  · exact (runPrims_xe _ _ _).hk
  · exact (moveFirst_xe _ _ _).hk
  · rcases sacrifice_shape g si with e | ⟨z, _, _, e⟩ <;> rw [e]
    · exact HK.refl _
    · exact (moveBf_xe _ _ _).hk

theorem wardPay_hk (R : Rules) (c : CS) : WK c.ps.s (wardPay R c).ps.s := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · exact HK.refl _
  · show HK c.ps.s.g (tokGone g')
    exact (hc.pres (fun g => HK c.ps.s.g g) (fun e g he hg => hg.trans (payE_hk pl e g he)) (HK.refl _)).trans
      (XE.hk ⟨rfl, rfl, rfl⟩)

theorem tmoveT_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    WK c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · exact (wardPay_hk R c).trans (gpass_hk _ _ _ (fun x s => effT_hk _ dest tgt legal hR x s) (wardPay R c).ps)
  · exact tmove_hk R hR _ c

theorem tplayT_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), WK c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => HK.refl _
  | m :: ms, c => (tmoveT_hk R hR ctr cpy dest tgt legal m c).trans (tplayT_hk R hR ctr cpy dest tgt legal ms _)

theorem cmove_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (X : RCtx) (hX : DrawHK X) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    WK s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show WK s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_hk R hR ctr cpy dest tgt legal m s.c
    cases m <;> exact this
  | block dp B => hkg
  | protect _ _ _ => simp only [CMove.apply0]; hkg
  | band _ _ => hkg
  | attackAt ap as =>
    simp only [CMove.apply0]
    exact tmoveT_hk R hR ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap =>
    show HK s.c.ps.s.g (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g }).g
    exact (drawC_hk X hX ap s.c.ps.s.g).trans (window_hk _ _ _ _)
  | fight dp asg =>
    simp only [CMove.apply0]; split
    · exact damageStepR_hk _ _ _ _
    · exact HK.refl _

theorem cplay_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (X : RCtx) (hX : DrawHK X) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), WK s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => HK.refl _
  | m :: ms, s => (cmove_hk R hR X hX ctr cpy dest tgt legal m s).trans (cplay_hk R hR X hX ctr cpy dest tgt legal ms _)

theorem settleC_hk (R : Rules) (c : CS) : WK c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · hkg
  · exact window_hk R.abil _ _ _

theorem landC_hk (R : Rules) (c : CS) (pl i : Nat) : WK c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · hkg
  · split <;> hkg

end CR.HookKeepP5
