import CR.OutsideRun
import CR.Assimilate
import CR.CtlRunP1
import CR.CtlRunP2
set_option linter.deprecated false
-- part 3 of CR.CtlRun (lines 265-368 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CtlRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem activate_or (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : OR c.ps.s (activate abil m c pl src k cs).ps.s :=
  OR.of_keeps (Lib.activate_keeps abil m c pl src k cs)

theorem activateMana_or (mab paying) (c : CS) (pl src k : Nat) :
    OR c.ps.s (activateMana mab paying c pl src k).ps.s :=
  OR.of_keeps (Lib.activateMana_keeps mab paying c pl src k)

theorem move_or (R : Rules) (m : Move) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; ck_rfl; (unfold xsCast; split; ck_by cast_or _ _ _ c pl i; ck_by cast_or _ _ _ c pl i))
  | act pl src k cs => ck_by activate_or _ _ c pl src k cs
  | mana pl src k paying => ck_by activateMana_or _ _ c pl src k
  | pass => ck_by gpass_or _ _ _ (fun x s => effOf_or R.eff x s) c.ps

theorem tmove_or (R : Rules) (m : TMove) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => ck_by move_or R m c
  | check k active => ck_by window_or R.abil k active _
  | _ => ck_rfl

theorem payE_ctleffs (pl : Nat) (e : EffI) (g : Game) (he : PayE pl e) :
    (e.run g).ctleffs = g.ctleffs := by
  have hp : ¬ HasCtl e := by
    induction he with
    | seq _ _ ha hb => exact fun h => h.elim ha hb
    | discard => simp [discardEffect, HasCtl]
    | discardEnter =>
      simp [wardDiscardEnter, discardEffect, ReplGame.entE, ReplGame.entX, ReplGame.copyF, HasCtl]
      intro entrant entered
      repeat' split <;> simp_all [HasCtl]
    | unprepare _ => simp [HasCtl]
    | discardReveal _ _ _ valid => simpa [wardDiscardReveal, HasCtl] using valid
    | _ => exact id
  exact run_ctl_eq e g hp

theorem wardPay_ctl (R : Rules) (c : CS) : (wardPay R c).ps.s.g.ctleffs = c.ps.s.g.ctleffs := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.ctleffs = c.ps.s.g.ctleffs
    exact hc.pres (fun g => g.ctleffs = c.ps.s.g.ctleffs) (fun e g he hg => by
      exact (payE_ctleffs pl e g he).trans hg) rfl

theorem tmoveT_or (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    OR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : OR c.ps.s (wardPay R c).ps.s := OR.same (wardPay_ctl R c)
    exact (gpass_or _ _ _ (fun x s => effT_or _ dest tgt legal x s) (wardPay R c).ps).after hw
  · ck_by tmove_or R _ c

theorem tplayT_or (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), OR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by ck_rfl
  | m :: ms, c => (tplayT_or R ctr cpy dest tgt legal ms _).after (tmoveT_or R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    OR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show OR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_or R ctr cpy dest tgt legal m s.c
    cases m <;> ck_by this
  | block dp B => ck_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> ck_rfl
  | band _ _ => ck_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    ck_by tmoveT_or R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap =>
    show OR s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_or _ _ _ _).after (OR.sub (drawC_ctl X ap s.c.ps.s.g))
  | fight dp asg => simp only [CMove.apply0]; split <;> ck_rfl

/-- the combat loop keeps OR (no delayed trigger returns) -/
theorem cplay_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), OR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by ck_rfl
  | m :: ms, s => (cplay_or R X ctr cpy dest tgt legal ms _).after (cmove_or R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_or (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : OR s (entW R X p s) := by
  let entered := entW0 R X p s
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  change OR s (begT R.abil p entered R.tmore R.tonce more)
  refine (begT_or _ _ _).after ?_
  show OR s (entW0 R X p s)
  unfold entW0; split
  · apply (window_or _ _ _ _).after
    apply OR.sub
    apply drawStepC_preserves X p.active s.g (fun state => ∀ x ∈ s.g.ctleffs, x ∈ state.ctleffs) (fun _ h => h)
    intro state seat h x hx
    exact drawC_ctl X seat state x (h x hx)
  · split
    · ck_rfl
    · intro e he hl
      show e ∈ (tbaG R p (loreG p (enterPDN X p s.g))).ctleffs
      rw [show (tbaG R p (loreG p (enterPDN X p s.g))).ctleffs = (loreG p (enterPDN X p s.g)).ctleffs by unfold tbaG; split <;> rfl]
      rw [show (loreG p (enterPDN X p s.g)).ctleffs = (enterPDN X p s.g).ctleffs by unfold loreG; split <;> rfl]
      revert e hl he; unfold enterPDN; split
      · intro e he hl
        simp only [untapPermanents]
        rw [show (dnEnter X p (phasePrepare s.g.out (phStep p.active s.g))).ctleffs =
          (phasePrepare s.g.out (phStep p.active s.g)).ctleffs by unfold dnEnter; split <;> rfl]
        rw [phasePrepare_frame (·.ctleffs) (fun _ _ _ => rfl)]
        simp only [phStep, phEnd, List.mem_filter]
        refine ⟨by simpa [phaseEvent, phaseOut, phaseIn] using he, ?_⟩
        revert hl; cases e.2.2 <;> simp [DDur.lasting, DDur.on]
      · exact fun e he hl => enter_ctl p s.g e he (DDur.lasting_eot _ hl)


theorem thenW_or (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : OR s (thenW R X p src s) := by
  unfold thenW; split
  · ck_rfl
  · rename_i e _
    exact (window_or _ _ _ _).after (OR.sub (run_ctl_sub e s.g))

theorem advStepX_or (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : OR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · ck_rfl
  · ck_by (entW_or R X _ _).after (thenW_or R X _ _ _)

theorem settleC_or (R : Rules) (c : CS) : OR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · ck_rfl
  · ck_by window_or R.abil _ _ _

theorem landC_or (R : Rules) (c : CS) (pl i : Nat) : OR c.ps.s (landC R c pl i).ps.s :=
  OR.of_keeps (Lib.landC_keeps R c pl i)

end CR.CtlRun
