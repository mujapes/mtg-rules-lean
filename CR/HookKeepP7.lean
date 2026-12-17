import CR.HookKeepP6
set_option linter.deprecated false
/-!
# R61 (GAPS 340): HK frame, stage 3 (one input: fcstep, fcrun, gstep)

fcstep keeps the hooks when the effect table and the loop's effect table (effLoop) satisfy HKD,
the draw replacement satisfies DrawHK, and every generic special action (Rules.sa) only appends
ext 23 rows (SaHK; SAct.run never touches entH / entJ). General: all Rules, all states, all inputs.
-/
namespace CR.HookKeepP7
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP3 CR.HookKeepP4 CR.HookKeepP5 CR.HookKeepP6
open CR.FcastRun

/-- card-data condition on the generic special actions: ext 23 rows are only appended -/
def SaHK (R : Rules) : Prop := ∀ k pl (g : Game), g.ext KwSneak.sneakTgtTag <+: (R.sa k).e pl g KwSneak.sneakTgtTag

theorem saRun_hk (a : SAct) (pl : Nat) (g : Game) (h : g.ext KwSneak.sneakTgtTag <+: a.e pl g KwSneak.sneakTgtTag) :
    HK g (a.run pl g) := ⟨rfl, rfl, h⟩

theorem put_hk (g : Game) (tag : Nat) (row : List Int) : HK g (Ext.put g tag row) := by
  refine ⟨rfl, rfl, ?_⟩
  show _ <+: (if KwSneak.sneakTgtTag = tag then _ else _)
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem revealOne_hk (g : Game) (i : Nat) : HK g (RevealLoop.revealOne g i) := by
  unfold RevealLoop.revealOne; split
  · exact HK.refl _
  · exact put_hk g RevealLoop.revTag (RevealLoop.revealRow g i)

theorem foldl_hk {α : Type} (f : Game → α → Game) (hf : ∀ g a, HK g (f g a)) :
    ∀ (l : List α) (g : Game), HK g (l.foldl f g)
  | [], _ => HK.refl _
  | a :: l, g => (hf g a).trans (foldl_hk f hf l _)

theorem discWb_hk (g : Game) (pl i : Nat) : HK g (discWb g pl i) := by
  refine ⟨rfl, rfl, ?_⟩
  show g.ext KwSneak.sneakTgtTag <+: (if _ then _ else g.ext) KwSneak.sneakTgtTag
  split
  · unfold ReplGame.wbG; split <;> simp [ReplGame.rTag, KwSneak.sneakTgtTag]
  · exact List.prefix_refl _

theorem specialActionPayLife_hk (player amount : Nat) (c : CS) :
    HK c.ps.s.g (specialActionPayLife player amount c).ps.s.g := by
  unfold specialActionPayLife
  dsimp only [setGame]
  split
  · exact HK.refl _
  · let trace := ReplGame.traceG c.ps.s.g
      (.prim player (.life player (-(amount : Int))))
    have stored : HK c.ps.s.g (ReplGame.wbG trace c.ps.s.g) := by
      unfold ReplGame.wbG
      split
      · exact HK.refl _
      · exact ⟨rfl, rfl, by simp [ReplGame.rTag, KwSneak.sneakTgtTag]⟩
    have life (g : Game) (d : Int) : HK g (prim player g (.life player d)) := by
      simp only [prim]
      split <;> exact ⟨rfl, rfl, List.prefix_refl _⟩
    exact stored.trans (life _ _)

private theorem discardWithReplacement_hk (g : Game) (pl i : Nat) :
    HK g (discardWithReplacement g pl i) := by
  have moved : HK g (discardMove g pl i) := by
    have base := discWb_hk g pl i
    rcases discardMove_cases g pl i with same | ordinary | ⟨card, _, _, mods, entered⟩
    · rwa [same]
    · rw [ordinary]; exact base.trans (run_hk _ _ trivial)
    · rw [entered]
      apply base.trans
      refine ⟨rfl, rfl, ?_⟩
      show (discWb g pl i).ext 23 <+: (castFallbackEnter (discWb g pl i) card mods).ext 23
      unfold castFallbackEnter ReplStack.fin
      split <;> simp [ReplGame.ctlRow, ReplStack.hookG, toBf, battlefieldEntryExt,
        battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, counterStampTag, lsTag]
  refine ⟨rfl, rfl, ?_⟩
  change g.ext 23 <+: (discardWithReplacement g pl i).ext 23
  simpa only [discardWithReplacement, ReplGame.recordReplacedDiscardMadness,
    ReplGame.revealDiscardResult, recordDiscard, recordDiscardAt, discardReceiptTag,
    KwSneak.sneakTgtTag, Nat.reduceEqDiff, ite_false] using moved.2.2

theorem specialAction_hk (a : SAct) (pos : TurnPos) (c : CS) (pl : Nat)
    (h : ∀ g, g.ext KwSneak.sneakTgtTag <+: a.e pl g KwSneak.sneakTgtTag) :
    HK c.ps.s.g (specialActionApply a pos c pl).ps.s.g := by
  have base : HK c.ps.s.g (specialActionBase a pos c pl).ps.s.g :=
    (specialActionPayLife_hk pl _ (specialActionPaid a pos c pl)).trans
      (saRun_hk (specialActionAt a pos) pl _ (h _))
  change HK c.ps.s.g (specialActionMove a pos c pl).ps.s.g
  unfold specialActionMove
  dsimp only
  split
  · rename_i id _
    exact base.trans (run_hk (.fromOut pl (fun card => card.p.id == id) .hand) _ trivial)
  · split
    · exact base
    · exact base.trans (discardWithReplacement_hk _ _ _)

private theorem discardTo_hk (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) :
    HK g (discardTo R pl ids g) :=
  foldl_hk (fun g i => if overMax R g pl then discardWithReplacement g pl i else g)
    (fun g i => by
      split
      · exact discardWithReplacement_hk g pl i
      · exact HK.refl _) ids g

theorem discG_hk (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : HK g (discG R pl ids g) := by
  have h1 := discardTo_hk R pl ids g
  unfold discG; dsimp only; split
  · exact h1
  · exact h1.trans ⟨rfl, rfl, List.prefix_refl _⟩

theorem discTeamG_hk (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) :
    HK g (discTeamG R ap ids g).1 := by
  apply discTeamG_preserves R ap ids g (HK g) (HK.refl g)
  · exact fun state pl h => h.trans (discardTo_hk R pl ids state)
  · exact fun _ h => h.trans ⟨rfl, rfl, List.prefix_refl _⟩

/-- trigC (708.9 reveals through EnterTF.postMove) only appends ext rows -/
theorem trigC_hk (abil fx once pre) (cc : CC) : WK cc.c.ps.s (trigC abil fx once pre cc).c.ps.s :=
  ⟨rfl, rfl, (foldl_hk _ revealOne_hk _ cc.c.ps.s.g).2.2⟩

private theorem megamorphCounter_hk (g : Game) (i : Nat) : HK g (megamorphCounter g i) := by
  let trace := ReplGame.traceG g (.prim i (.plus i 1))
  have written : HK g (ReplGame.wbG trace g) := by
    refine ⟨rfl, rfl, ?_⟩
    unfold ReplGame.wbG
    split <;> simp [ReplGame.rTag, KwSneak.sneakTgtTag]
  unfold megamorphCounter
  dsimp only
  split
  · exact written.trans (prim_xe _ _ _).hk
  · exact written

private theorem upReady_hk (R : Rules) (cc : CC) (pl i : Nat) :
    WK cc.c.ps.s (upReady R cc pl i).c.ps.s := by
  let g := cc.c.ps.s.g
  have face : HK g (turnUpLogged g i (R.upChoice g i)) := by
    refine ⟨rfl, rfl, ?_⟩
    simp [turnUpLogged, upG, StickerClock.renew, StickerTrace.tag, KwSneak.sneakTgtTag, turnUpXTag]
  have board : HK g (upBoard R g i) := by
    refine ⟨rfl, rfl, ?_⟩
    unfold upBoard
    dsimp only
    split
    · exact (face.trans (megamorphCounter_hk _ i)).2.2
    · exact face.2.2
  exact HK.trans board (trigC_hk _ _ _ _ _)

theorem fcAct_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (X : RCtx) (hX : DrawHK X) (ctr cpy dest tgt legal ap m) (cc : CC) :
    WK cc.c.ps.s (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s :=
  fcAct_rel (fun a b => WK a b) (fun h2 h1 => HK.trans h1 h2) R ctr cpy dest tgt legal X _ m cc
    (cmove_hk R hR X hX ctr cpy dest tgt legal) (fun _ _ => trigC_hk _ _ _ _ _)
    (fun _ _ => HK.refl _) (fun _ => HK.refl _)
    (fun w e h => ⟨rfl, rfl, by show w.g.ext 23 <+: e 23; rw [h 23 (by decide) (by decide)]; exact List.prefix_refl _⟩)

private theorem saK_hk (kind owner : Nat) (g0 g1 : Game) : HK g1 (saK kind owner g0 g1) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [saK_ext_other _ _ _ _ _ (by decide)]
  exact List.prefix_refl _

private theorem fcCastAct_hk (R : Rules)
    (X : RCtx) (hX : DrawHK X) (ctr cpy dest tgt legal ap pl card required choice)
    (cc : CC) (start result : FC)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result.cc)
    (hR : ∀ y, HKD (R.eff y)) (prior : WK start.cc.c.ps.s cc.c.ps.s) :
    WK start.cc.c.ps.s result.cc.c.ps.s :=
  prior.trans (fcCastAct_rel (fun a b => WK a b) (fun h2 h1 => HK.trans h1 h2) R ctr cpy dest tgt legal X
    ap pl card required choice cc result.cc success
    (cmove_hk R hR X hX ctr cpy dest tgt legal) (fun _ _ => trigC_hk _ _ _ _ _)
    (fun _ _ => HK.refl _) (fun _ => HK.refl _)
    (fun w e h => ⟨rfl, rfl, by show w.g.ext 23 <+: e 23; rw [h 23 (by decide) (by decide)]; exact List.prefix_refl _⟩)
    (fun w e h => (payE_hk _ e w.g h).trans (XE.hk ⟨rfl, rfl, rfl⟩)))

theorem fcstep_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (hL : ∀ s y, HKD (effLoop s R y)) (X : RCtx) (hX : DrawHK X)
    (hS : SaHK R) (hT : HookKeepP6.TbaHK R) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    WK s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm := fun tg' m cc => fcAct_hk (rulesC s R) (hL s) X hX ctr cpy dest tg' legal s.pos.active m cc
  have hcR := fun m cc => cmove_hk R hR X hX ctr cpy dest tgt legal m cc
  unfold fcstep; dsimp only
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos hd]
    split
    · unfold discStep; split
      · dsimp only; split
        · exact discTeamG_hk _ _ _ _
        · refine HK.trans ?_ (hcR _ _); exact discTeamG_hk _ _ _ _
      · exact HK.refl _
    · exact HK.trans (advStepX_hk R _ (skipX_hk R s X hX) hT a (fsOf s)) (settleC_hk R _)
  · rw [if_neg hd]
    split
    · split
      · exact HK.refl _
      · rename_i mv tg _
        have hp : WK s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> exact HK.refl _
        exact hp.trans (hcm _ _ _)
    · split; exact hcm _ _ _; exact HK.refl _
    · split; exact hcm _ _ _; exact HK.refl _
    · split; exact hcm _ _ _; exact HK.refl _
    · rename_i i
      split
      · have moved := landC_hk R s.cc.c (landActor R s i) i
        have collected := trigC_hk R.abil R.tmore R.tonce s.cc.c.ps.s.g
          { s.cc with c := landC R s.cc.c (landActor R s i) i }
        exact (moved.trans collected).trans (hcR _ _)
      · exact HK.refl _
    · split; exact hcm _ _ _; exact HK.refl _
    · exact HK.refl _
    · refine HK.trans ?_ (hcR _ _); exact ⟨rfl, rfl, List.prefix_refl _⟩
    · refine HK.trans ?_ (hcR _ _); exact ⟨rfl, rfl, List.prefix_refl _⟩
    · split
      · exact HK.refl _
      · split
        · split
          · split
            · exact HK.refl _
            · rename_i _ success
              refine fcCastAct_hk _ X hX ctr cpy dest _ legal s.pos.active _ _ _ _ _ s _ success ?_ ?_
              · exact fun y => hL s y
              · exact fdIn_hk _ _ _ _ _ _ _ _ _ _ _
          · exact HK.refl _
        · exact HK.refl _
    · exact hcm _ _ _
    · split
      · exact (upReady_hk R s.cc _ _).trans (hcR _ _)
      · exact HK.refl _
    · split
      · split
        · refine HK.trans ?_ (hcR _ _)
          show HK _ (saK _ _ _ (saG _ _ _ _))
          refine HK.trans ?_ (saK_hk _ _ _ _)
          exact ((moveFirst_xe _ _ _).hk.trans ⟨rfl, rfl, List.prefix_refl _⟩)
        · exact HK.refl _
      · exact HK.refl _
    · split
      · unfold fcRound
        exact ((specialAction_hk _ _ _ _ (hS _ _)).trans (trigC_hk _ _ _ _ _)).trans (hcR _ _)
      · exact HK.refl _

theorem fcrun_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (hL : ∀ s y, HKD (effLoop s R y)) (X : RCtx) (hX : DrawHK X)
    (hS : SaHK R) (hT : HookKeepP6.TbaHK R) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), WK s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => HK.refl _
  | i :: is, s => (fcstep_hk R hR hL X hX hS hT ctr cpy dest tgt legal a s i).trans (fcrun_hk R hR hL X hX hS hT ctr cpy dest tgt legal a is _)

theorem gstep_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (hL : ∀ s y, HKD (effLoop s R y)) (X : RCtx) (hX : DrawHK X)
    (hS : SaHK R) (hT : HookKeepP6.TbaHK R) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    WK s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · exact HK.refl _
  · split
    · exact fcstep_hk R hR hL X hX hS hT ctr cpy dest tgt legal a s _
    · exact GameValidAll.fcstepF_rel (fun a b => WK a.cc.c.ps.s b.cc.c.ps.s) (fun _ => HK.refl _) (fun h1 h2 => h1.trans h2) R ctr cpy dest tgt legal X a
        (fun s i => fcstep_hk R hR hL X hX hS hT ctr cpy dest tgt legal a s i)
        (fun s j k transformed => saRun_hk (GameValidAll.faceSA j k transformed) 0 _ (by
          cases transformed <;> simp [GameValidAll.faceSA, GameValidAll.faceChoiceExt, interchangeableNameTag,
            EnterTF.mark, EnterTF.etfTag,
            Ext.put, KwSneak.sneakTgtTag, ReplGame.rTag, List.prefix_refl])) s i

end CR.HookKeepP7
