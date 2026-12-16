import CR.AnnRun
import CR.TargetRule
import CR.EtgRunP1
import CR.EtgRunP2
set_option linter.deprecated false
-- part 3 of CR.EtgRun (lines 263-385 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.EtgRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents
open CR.TargetRule CR.AnnRun
variable {L : Game → Tgt → Bool}

theorem landC_er (R : Rules) (c : CS) (pl i : Nat) : ER L c.ps.s (landC R c pl i).ps.s :=
  ER.of_keeps (Lib.landC_keeps R c pl i)

theorem fcstep_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) (s : FC) (i : FIn) :
    ER L s.cc.c.ps.s (fcstep R ctr cpy dest tgt L X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (ER L) (fun _ => ER.same rfl rfl) (fun h2 h1 => h2.after h1) R X ctr cpy dest tgt L a s i (hDelayed := fun _ _ => ER.same rfl rfl) (hpay := fun _ _ _ _ => ER.same rfl rfl) (h93 := fun _ _ _ => ER.same rfl rfl)
    (cmove_er · X ctr cpy dest · L) (trigC_er) (fun _ _ => by er_rfl) (fun gr tg cc => annW_er tg L (tchPrune gr cc)) (settleC_er R)
    (fun X' fs => advStepX_er R X' a fs) (landC_er R) (fun mv _ hb => preAct_er s _ mv (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hb).1).2)
    (fun _ => by er_rfl) (fun _ => by er_rfl) (fun _ _ _ _ => by er_rfl) (fun _ => by er_rfl)
    (fun _ _ _ _ _ _ _ _ _ => by unfold phyG; split <;> er_rfl) (fun _ _ _ _ _ _ => by er_rfl) (fun _ _ => by er_rfl)
    (fun _ _ _ => by er_rfl)
    (fun _ _ _ => by er_rfl)

/-- whole games in the rules' turn order keep ER L -/
theorem fcrun_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) :
    ∀ (is : List FIn) (s : FC), ER L s.cc.c.ps.s (fcrun R ctr cpy dest tgt L X a is s).cc.c.ps.s
  | [], _ => by er_rfl
  | i :: is, s => (fcrun_er R X ctr cpy dest tgt L a is _).after (fcstep_er R X ctr cpy dest tgt L a s i)

theorem gstep_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) (s : FC) (i : FIn) :
    ER L s.cc.c.ps.s (gstep R ctr cpy dest tgt L X a s i).cc.c.ps.s := by
  unfold gstep; split
  · er_rfl
  · split
    · er_by fcstep_er R X ctr cpy dest tgt L a s _
    · er_by GameValidAll.fcstepF_relW (ER L) (fun _ => ER.same rfl rfl) (fun h2 h1 => h2.after h1) R ctr cpy dest tgt L X a (fun s i => fcstep_er R X ctr cpy dest tgt L a s i) (fun _ _ _ => by er_rfl) s i   -- R96

theorem grun_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) :
    ∀ (is : List FIn) (s : FC), ER L s.cc.c.ps.s (grun R ctr cpy dest tgt L X a is s).cc.c.ps.s
  | [], _ => by er_rfl
  | i :: is, s => (grun_er R X ctr cpy dest tgt L a is _).after (gstep_er R X ctr cpy dest tgt L a s i)

/-! ## 800.4a players leaving -/

theorem purge_er (pl : Nat) (s : WG) : ER L s (purge pl s) := by er_rfl

theorem purgeFold_er : ∀ (l : List Nat) (s : WG),
    ER L s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by er_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_er ps _).after ?_
    split <;> er_rfl

theorem purgeAll_er (s : WG) : ER L s (purgeAll s) := purgeFold_er _ s

theorem purgeFC_er (R : Rules) (s : FC) : ER L s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_er R (pcs s)).after (purgeAll_er s.cc.c.ps.s)

theorem annFC_er (R ctr cpy dest tgt L X) (s : FC) :
    ER L s.cc.c.ps.s (annFC R ctr cpy dest tgt L X s).cc.c.ps.s := by
  unfold annFC; split
  · er_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) L X s.pos.active
      (fun cc => ER L s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_er _ X ctr cpy dest _ L _ _).after ((trigC_er _ _ _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) h)))
      annFuel s.cc (by er_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_er (X : RCtx) (t : FC) {a : WG} (h : ER L a t.cc.c.ps.s) : ER L a (dnFC X t).cc.c.ps.s :=
  (show ER L t.cc.c.ps.s (dnFC X t).cc.c.ps.s by er_rfl).after h

theorem lstep_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) (s : FC) (i : FIn) :
    ER L s.cc.c.ps.s (lstep R ctr cpy dest tgt L X a s i).cc.c.ps.s := by
  unfold lstep; split
  · er_rfl
  · split
    · apply (annFC_er R ctr cpy dest tgt L X _).after ((purgeFC_er R _).after (dnFC_er X _ _))
      er_by cmove_er R X ctr cpy dest tgt L _ _
    · exact (annFC_er R ctr cpy dest tgt L X _).after ((purgeFC_er R _).after (dnFC_er X _ (gstep_er R X ctr cpy dest tgt L a s i)))



/-- THEOREM (whole games): over ANY run, every entry record at the end is one from the start or
was chosen, by an activation or a trigger's controller, in a state of the run where every target
passed the loop's rule `legalG` -/
theorem lrun_er (R : Rules) (ctr cpy dest tgt L) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), ER L s.cc.c.ps.s (lrun R ctr cpy dest tgt L X a is s).cc.c.ps.s
  | [], _ => by er_rfl
  | i :: is, s => (lrun_er R ctr cpy dest tgt L X a is _).after (lstep_er R X ctr cpy dest tgt L a s i)

/-- THEOREM (601.2c/602.2b/603.3d, whole games): from a game with no entry records, after ANY
inputs every record of every stack entry (spells' are kept in `chs`, see `lrun_targets_ok`;
activations and triggers here) was legal by `legalG` (card rule + protection/shroud/hexproof,
source = its object) in the state it was chosen in, a state no older than the start whose entry
counter is at most the record's id -/
theorem lrun_all_targets_ok (R : Rules) (ctr cpy dest tgt L) (X : RCtx) (a) (is : List FIn) (s : FC)
    (h0 : s.cc.c.ps.s.etg = []) :
    ∀ r ∈ (lrun R ctr cpy dest tgt L X a is s).cc.c.ps.s.etg, Born L s.cc.c.ps.s.efresh r := by
  intro r hr
  rcases (lrun_er R ctr cpy dest tgt L X a is s).2 r hr with h | h
  · rw [h0] at h; cases h
  · exact h

end CR.EtgRun
