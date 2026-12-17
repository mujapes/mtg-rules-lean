import CR.AnnRun
import CR.TargetRule
import CR.EtgRunP1
set_option linter.deprecated false
-- part 2 of CR.EtgRun (lines 139-262 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.EtgRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents
open CR.TargetRule CR.AnnRun
variable {L : Game → Tgt → Bool}

theorem effCC_er (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    ER L s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ ((ER L) s)
      (fun t c lastKnown _ h => (copyWG_er t _ (some c) lastKnown).after h) (effC_er _ x s)
  · exact (copyWG_er _ _ _).after (effC_er _ x s)

theorem sxoRun_er (s : WG) : ER L s (sxoRun s) :=
  sxoRun_ind (ER L) (fun _ => by er_rfl) (fun _ _ _ a b => b.after a) (fun _ => by er_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_er _ _ _
      · exact (show ER L (leaveStack t q.1 .exile) _ by er_rfl).after (leaveStack_er _ _ _)
    · exact leaveStack_er _ _ _) s

theorem effF_er (tbl dest) (x) (s : WG) : ER L s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, ER] using
      (leaveStack_er (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_er _).after (effCC_er tbl x s))
  · exact (sxoRun_er _).after (effCC_er tbl x s)

theorem effT0_er (tbl dest tgt L) (x) (s : WG) : ER L s (effT0 tbl dest tgt L x s) := by
  unfold effT0; split
  · split
    · er_rfl
    · split
      · exact counterWG_er s (wardTgt x).1
      · exact eraseU_er s _
  split
  · exact (auraRes_er _ _ _ _).after ((effF_er _ dest x _).after (show ER L s (if isSpell x then s else curSet x (tgt x) L s) by split <;> er_rfl))
  · split <;> er_rfl

theorem effT_er (tbl dest tgt L) (x) (s : WG) : ER L s (effT tbl dest tgt L x s) :=
  effT0_er tbl dest (tgtE s tgt) L x s

/-! ## player moves -/

theorem cast_er (cost sorc mp) (c : CS) (pl i : Nat) : ER L c.ps.s (Gm.cast cost sorc mp c pl i).ps.s :=
  ER.of_keeps (Lib.cast_keeps cost sorc mp c pl i)

theorem activate_er (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : ER L c.ps.s (activate abil m c pl src k cs).ps.s :=
  ER.of_keeps (Lib.activate_keeps abil m c pl src k cs)

theorem activateMana_er (mab paying) (c : CS) (pl src k : Nat) :
    ER L c.ps.s (activateMana mab paying c pl src k).ps.s :=
  ER.of_keeps (Lib.activateMana_keeps mab paying c pl src k)

theorem move_er (R : Rules) (m : Move) (c : CS) : ER L c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; er_rfl; (unfold xsCast; split; er_by cast_er _ _ _ c pl i; er_by cast_er _ _ _ c pl i))
  | act pl src k cs => er_by activate_er _ _ c pl src k cs
  | mana pl src k paying => er_by activateMana_er _ _ c pl src k
  | pass => er_by gpass_er _ _ _ (fun x s => effOf_er R.eff x s) c.ps

theorem tmove_er (R : Rules) (m : TMove) (c : CS) : ER L c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => er_by move_er R m c
  | check k active => er_by window_er R.abil k active _
  | _ => er_rfl

theorem tmoveT_er (R : Rules) (ctr cpy dest tgt L) (m : TMove) (c : CS) :
    ER L c.ps.s (m.applyT R ctr cpy dest tgt L c).ps.s := by
  unfold TMove.applyT; split
  · have hw : ER L c.ps.s (wardPay R c).ps.s := by
      rcases wardPay_cases R c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e] <;> er_rfl
    exact (gpass_er _ _ _ (fun x s => effT_er _ dest tgt L x s) (wardPay R c).ps).after hw
  · er_by tmove_er R _ c

theorem tplayT_er (R : Rules) (ctr cpy dest tgt L) :
    ∀ (ms : List TMove) (c : CS), ER L c.ps.s (tplayT R ctr cpy dest tgt L ms c).ps.s
  | [], _ => by er_rfl
  | m :: ms, c => (tplayT_er R ctr cpy dest tgt L ms _).after (tmoveT_er R ctr cpy dest tgt L m c)

/-! ## the combat loop (CMove) -/

theorem cmove_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L) (m : CMove) (s : CC) :
    ER L s.c.ps.s (m.apply R ctr cpy dest tgt L X s).c.ps.s := by
  show ER L s.c.ps.s (m.apply0 R ctr cpy dest tgt L X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_er R ctr cpy dest tgt L m s.c
    cases m <;> er_by this
  | block dp B => er_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> er_rfl
  | band _ _ => er_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    er_by tmoveT_er R ctr cpy dest tgt L (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap => er_by window_er R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> er_rfl

/-- the combat loop keeps ER L (no delayed trigger returns) -/
theorem cplay_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L) :
    ∀ (ms : List CMove) (s : CC), ER L s.c.ps.s (cplay R ctr cpy dest tgt L X ms s).c.ps.s
  | [], _ => by er_rfl
  | m :: ms, s => (cplay_er R X ctr cpy dest tgt L ms _).after (cmove_er R X ctr cpy dest tgt L m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_er (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : ER L s (entW R X p s) := by
  let entered := entW0 R X p s
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  change ER L s (begT R.abil p entered R.tmore R.tonce more)
  refine (begT_er _ _ _).after ?_
  show ER L s (entW0 R X p s)
  unfold entW0; split
  · er_by window_er R.abil _ _ _
  · split <;> er_rfl


theorem thenW_er (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : ER L s (thenW R X p src s) := by
  unfold thenW; split
  · er_rfl
  · er_by window_er R.abil _ _ _

theorem advStepX_er (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : ER L fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · er_rfl
  · er_by (entW_er R X _ _).after (thenW_er R X _ _ _)

theorem settleC_er (R : Rules) (c : CS) : ER L c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · er_rfl
  · er_by window_er R.abil _ _ _

end CR.EtgRun
