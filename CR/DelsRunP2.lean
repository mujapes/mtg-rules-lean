import CR.PTFixed
import CR.DelayExpire
import CR.DelsRunP1
set_option linter.deprecated false
-- part 2 of CR.DelsRun (lines 134-228 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.DelsRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

theorem activate_dr (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : DR c.ps.s (activate abil m c pl src k cs).ps.s :=
  DR.of_keeps (Lib.activate_keeps abil m c pl src k cs)

theorem activateMana_dr (mab paying) (c : CS) (pl src k : Nat) :
    DR c.ps.s (activateMana mab paying c pl src k).ps.s :=
  DR.of_keeps (Lib.activateMana_keeps mab paying c pl src k)

theorem move_dr (R : Rules) (m : Move) (c : CS) : DR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; dr_rfl; (unfold xsCast; split; dr_by cast_dr _ _ _ c pl i; dr_by cast_dr _ _ _ c pl i))
  | act pl src k cs => dr_by activate_dr _ _ c pl src k cs
  | mana pl src k paying => dr_by activateMana_dr _ _ c pl src k
  | pass => dr_by gpass_dr _ _ _ (fun x s => effOf_dr R.eff x s) c.ps

theorem tmove_dr (R : Rules) (m : TMove) (c : CS) : DR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => dr_by move_dr R m c
  | check k active => dr_by window_dr R.abil k active _
  | _ => dr_rfl

theorem tmoveT_dr (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    DR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : DR c.ps.s (wardPay R c).ps.s := by
      rcases wardPay_cases R c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e] <;> dr_rfl
    exact (gpass_dr _ _ _ (fun x s => effT_dr _ dest tgt legal x s) (wardPay R c).ps).after hw
  · dr_by tmove_dr R _ c

theorem tplayT_dr (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), DR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by dr_rfl
  | m :: ms, c => (tplayT_dr R ctr cpy dest tgt legal ms _).after (tmoveT_dr R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    DR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show DR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_dr R ctr cpy dest tgt legal m s.c
    cases m <;> dr_by this
  | block dp B => dr_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> dr_rfl
  | band _ _ => dr_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    dr_by tmoveT_dr R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap => dr_by window_dr R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> dr_rfl

/-- the combat loop keeps DR (no delayed trigger returns) -/
theorem cplay_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), DR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by dr_rfl
  | m :: ms, s => (cplay_dr R X ctr cpy dest tgt legal ms _).after (cmove_dr R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_dr (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : DR s (entW R X p s) := by
  have entered : DR s (entW0 R X p s) := by
    unfold entW0; split
    · dr_by window_dr R.abil _ _ _
    · split <;> dr_rfl
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g (entW0 R X p s).g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  have began := (begT_dr R.abil p (entW0 R X p s) (fx := R.tmore) (once := R.tonce) (mo := more)).after entered
  dr_by began

theorem thenW_dr (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : DR s (thenW R X p src s) := by
  unfold thenW; split
  · dr_rfl
  · dr_by window_dr R.abil _ _ _

theorem advStepX_dr (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : DR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · dr_rfl
  · dr_by (entW_dr R X _ _).after (thenW_dr R X _ _ _)

theorem settleC_dr (R : Rules) (c : CS) : DR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · dr_rfl
  · dr_by window_dr R.abil _ _ _

theorem landC_dr (R : Rules) (c : CS) (pl i : Nat) : DR c.ps.s (landC R c pl i).ps.s :=
  DR.of_keeps (Lib.landC_keeps R c pl i)

end CR.DelsRun
