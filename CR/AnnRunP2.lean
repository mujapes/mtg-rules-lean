import CR.DelsRun
import CR.TargetEvents
import CR.AnnRunP1
set_option linter.deprecated false
-- part 2 of CR.AnnRun (lines 179-327 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.AnnRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents

/-! ## the combat loop (CMove) -/

theorem cmove_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    AR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show AR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_ar R ctr cpy dest tgt legal m s.c
    cases m <;> ar_by this
  | block dp B => ar_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> ar_rfl
  | band _ _ => ar_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    ar_by tmoveT_ar R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap => ar_by window_ar R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> ar_rfl

/-- the combat loop keeps AR (no delayed trigger returns) -/
theorem cplay_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), AR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by ar_rfl
  | m :: ms, s => (cplay_ar R X ctr cpy dest tgt legal ms _).after (cmove_ar R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_ar (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : AR s (entW R X p s) := by
  let entered := entW0 R X p s
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  change AR s (begT R.abil p entered R.tmore R.tonce more)
  refine (begT_ar _ _ _).after ?_
  show AR s (entW0 R X p s)
  unfold entW0; split
  · ar_by window_ar R.abil _ _ _
  · split <;> ar_rfl


theorem thenW_ar (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : AR s (thenW R X p src s) := by
  unfold thenW; split
  · ar_rfl
  · ar_by window_ar R.abil _ _ _

theorem advStepX_ar (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : AR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · ar_rfl
  · ar_by (entW_ar R X _ _).after (thenW_ar R X _ _ _)

theorem settleC_ar (R : Rules) (c : CS) : AR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · ar_rfl
  · ar_by window_ar R.abil _ _ _

theorem landC_ar (R : Rules) (c : CS) (pl i : Nat) : AR c.ps.s (landC R c pl i).ps.s :=
  AR.of_keeps (Lib.landC_keeps R c pl i)

theorem fcstep_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    AR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (AR) (fun _ => AR.same rfl rfl) (fun h2 h1 => h2.after h1) R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => AR.same rfl rfl) (hpay := fun _ _ _ _ => AR.same rfl rfl) (h93 := fun _ _ _ => AR.same rfl rfl)
    (cmove_ar · X ctr cpy dest · legal) (trigC_ar) (fun _ _ => by ar_rfl) (fun gr tg cc => annW_ar tg legal (tchPrune gr cc)) (settleC_ar R)
    (fun X' fs => advStepX_ar R X' a fs) (landC_ar R) (fun mv _ _ => by unfold preAct; split <;> ar_rfl)
    (fun _ => by ar_rfl) (fun _ => by ar_rfl) (fun _ _ _ _ => by ar_rfl) (fun _ => by ar_rfl)
    (fun _ _ _ _ _ _ _ _ _ => by unfold phyG; split <;> ar_rfl) (fun _ _ _ _ _ _ => by ar_rfl) (fun _ _ => by ar_rfl)
    (fun _ _ _ => by ar_rfl)
    (fun _ _ _ => by ar_rfl)

/-- whole games in the rules' turn order keep AR -/
theorem fcrun_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), AR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ar_rfl
  | i :: is, s => (fcrun_ar R X ctr cpy dest tgt legal a is _).after (fcstep_ar R X ctr cpy dest tgt legal a s i)

theorem gstep_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    AR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · ar_rfl
  · split
    · ar_by fcstep_ar R X ctr cpy dest tgt legal a s _
    · ar_by GameValidAll.fcstepF_relW (AR) (fun _ => AR.same rfl rfl) (fun h2 h1 => h2.after h1) R ctr cpy dest tgt legal X a (fun s i => fcstep_ar R X ctr cpy dest tgt legal a s i) (fun _ _ _ => by ar_rfl) s i   -- R96

theorem grun_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), AR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ar_rfl
  | i :: is, s => (grun_ar R X ctr cpy dest tgt legal a is _).after (gstep_ar R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_ar (pl : Nat) (s : WG) : AR s (purge pl s) := by ar_rfl

theorem purgeFold_ar : ∀ (l : List Nat) (s : WG),
    AR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by ar_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_ar ps _).after ?_
    split <;> ar_rfl

theorem purgeAll_ar (s : WG) : AR s (purgeAll s) := purgeFold_ar _ s

theorem purgeFC_ar (R : Rules) (s : FC) : AR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_ar R (pcs s)).after (purgeAll_ar s.cc.c.ps.s)

theorem annFC_ar (R ctr cpy dest tgt legal X) (s : FC) :
    AR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · ar_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => AR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_ar _ X ctr cpy dest _ legal _ _).after ((trigC_ar _ _ _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) h)))
      annFuel s.cc (by ar_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_ar (X : RCtx) (t : FC) {a : WG} (h : AR a t.cc.c.ps.s) : AR a (dnFC X t).cc.c.ps.s :=
  (show AR t.cc.c.ps.s (dnFC X t).cc.c.ps.s by ar_rfl).after h

theorem lstep_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    AR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · ar_rfl
  · split
    · apply (annFC_ar R ctr cpy dest tgt legal X _).after ((purgeFC_ar R _).after (dnFC_ar X _ _))
      ar_by cmove_ar R X ctr cpy dest tgt legal _ _
    · exact (annFC_ar R ctr cpy dest tgt legal X _).after ((purgeFC_ar R _).after (dnFC_ar X _ (gstep_ar R X ctr cpy dest tgt legal a s i)))



/-! ## the announce loop: fuel, completeness, ward -/

/-- everything logged has announced its targets -/
def annDone (cc : CC) : Prop := cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann

end CR.AnnRun
