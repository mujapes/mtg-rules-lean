import CR.DelsRun
import CR.OutsideGame
import CR.GameMain
import CR.OutsideRunP1
set_option linter.deprecated false
-- part 2 of CR.OutsideRun (lines 139-252 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.OutsideRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem effT_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT tbl dest tgt legal x s) :=
  effT0_or tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_or (cost sorc mp) (c : CS) (pl i : Nat) : OR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s :=
  OR.of_keeps (Lib.cast_keeps cost sorc mp c pl i)

theorem activate_or (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : OR c.ps.s (activate abil m c pl src k cs).ps.s :=
  OR.of_keeps (Lib.activate_keeps abil m c pl src k cs)

theorem activateMana_or (mab paying) (c : CS) (pl src k : Nat) :
    OR c.ps.s (activateMana mab paying c pl src k).ps.s :=
  OR.of_keeps (Lib.activateMana_keeps mab paying c pl src k)

theorem move_or (R : Rules) (m : Move) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; or_rfl; (unfold xsCast; split; or_by cast_or _ _ _ c pl i; or_by cast_or _ _ _ c pl i))
  | act pl src k cs => or_by activate_or _ _ c pl src k cs
  | mana pl src k paying => or_by activateMana_or _ _ c pl src k
  | pass => or_by gpass_or _ _ _ (fun x s => effOf_or R.eff x s) c.ps

theorem tmove_or (R : Rules) (m : TMove) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => or_by move_or R m c
  | check k active => or_by window_or R.abil k active _
  | _ => or_rfl

theorem payE_outside (pl : Nat) (e : EffI) (g : Game) (he : PayE pl e) :
    (e.run g).outside = g.outside := by
  have hp : ¬ BringsIn e := by
    induction he with
    | seq _ _ ha hb => exact fun h => h.elim ha hb
    | discard => simp [discardEffect, BringsIn]
    | discardEnter =>
      simp [wardDiscardEnter, discardEffect, ReplGame.entE, ReplGame.entX, ReplGame.copyF, BringsIn]
      intro entrant entered
      repeat' split <;> simp_all [BringsIn]
    | unprepare _ => simp [BringsIn]
    | discardReveal _ _ _ valid => simpa [wardDiscardReveal, BringsIn] using valid
    | _ => exact id
  exact run_outside_eq e g hp

theorem wardPay_out (R : Rules) (c : CS) : (wardPay R c).ps.s.g.outside = c.ps.s.g.outside := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.outside = c.ps.s.g.outside
    exact hc.pres (fun g => g.outside = c.ps.s.g.outside) (fun e g he hg => by
      exact (payE_outside pl e g he).trans hg) rfl

theorem tmoveT_or (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    OR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : OR c.ps.s (wardPay R c).ps.s := OR.same (wardPay_out R c)
    exact (gpass_or _ _ _ (fun x s => effT_or _ dest tgt legal x s) (wardPay R c).ps).after hw
  · or_by tmove_or R _ c

theorem tplayT_or (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), OR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by or_rfl
  | m :: ms, c => (tplayT_or R ctr cpy dest tgt legal ms _).after (tmoveT_or R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    OR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show OR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_or R ctr cpy dest tgt legal m s.c
    cases m <;> or_by this
  | block dp B => or_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> or_rfl
  | band _ _ => or_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    or_by tmoveT_or R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap =>
    show OR s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_or _ _ _ _).after (drawC_sub X ap s.c.ps.s.g)
  | fight dp asg => simp only [CMove.apply0]; split <;> or_rfl

/-- the combat loop keeps OR (no delayed trigger returns) -/
theorem cplay_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), OR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by or_rfl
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
    exact drawStepC_preserves X p.active s.g (fun state => state.outside.Sublist s.g.outside)
      (List.Sublist.refl _) (fun state seat h => (drawC_sub X seat state).trans h)
  · split
    · or_rfl
    · apply OR.same
      show (tbaG R p (loreG p (enterPDN X p s.g))).outside = s.g.outside
      rw [show (tbaG R p (loreG p (enterPDN X p s.g))).outside = (loreG p (enterPDN X p s.g)).outside by unfold tbaG; split <;> rfl]
      rw [show (loreG p (enterPDN X p s.g)).outside = (enterPDN X p s.g).outside by unfold loreG; split <;> rfl]
      unfold enterPDN; split
      · unfold dnEnter
        split <;> simp only [untapPermanents, dnTf, phasePrepare_frame (·.outside) (fun _ _ _ => rfl)] <;> rfl
      · show (enter p s.g).outside = s.g.outside; unfold enter; split <;> first | rfl | (simp only [drawG]; split <;> rfl)


theorem thenW_or (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : OR s (thenW R X p src s) := by
  unfold thenW; split
  · or_rfl
  · rename_i e _
    exact (window_or _ _ _ _).after (run_outside_sub e s.g)

theorem advStepX_or (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : OR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · or_rfl
  · or_by (entW_or R X _ _).after (thenW_or R X _ _ _)

theorem settleC_or (R : Rules) (c : CS) : OR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · or_rfl
  · or_by window_or R.abil _ _ _

theorem landC_or (R : Rules) (c : CS) (pl i : Nat) : OR c.ps.s (landC R c pl i).ps.s :=
  OR.of_keeps (Lib.landC_keeps R c pl i)

end CR.OutsideRun
