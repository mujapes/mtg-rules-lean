import CR.PTFixed
import CR.DelayExpire
import CR.DelsRunP1
import CR.DelsRunP2
set_option linter.deprecated false
-- part 3 of CR.DelsRun (lines 229-363 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.DelsRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

theorem fcstep_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    DR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (DR) (fun _ => DR.same rfl rfl) (fun h2 h1 => h2.after h1) R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => DR.same rfl rfl) (hpay := fun _ _ _ _ => DR.same rfl rfl) (h93 := fun _ _ _ => DR.same rfl rfl)
    (cmove_dr · X ctr cpy dest · legal) (trigC_dr) (fun _ _ => by dr_rfl) (fun _ _ _ => by dr_rfl) (settleC_dr R)
    (fun X' fs => advStepX_dr R X' a fs) (landC_dr R) (fun mv _ _ => by unfold preAct; split <;> dr_rfl)
    (fun _ => by dr_rfl) (fun _ => by dr_rfl) (fun _ _ _ _ => by dr_rfl) (fun _ => by dr_rfl)
    (fun _ _ _ _ _ _ _ _ _ => by unfold phyG; split <;> dr_rfl) (fun _ _ _ _ _ _ => by dr_rfl) (fun _ _ => by dr_rfl)
    (fun _ _ _ => by dr_rfl)
    (fun _ _ _ => by dr_rfl)

/-- whole games in the rules' turn order keep DR -/
theorem fcrun_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), DR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by dr_rfl
  | i :: is, s => (fcrun_dr R X ctr cpy dest tgt legal a is _).after (fcstep_dr R X ctr cpy dest tgt legal a s i)

theorem gstep_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    DR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · dr_rfl
  · split
    · dr_by fcstep_dr R X ctr cpy dest tgt legal a s _
    · dr_by GameValidAll.fcstepF_relW (DR) (fun _ => DR.same rfl rfl) (fun h2 h1 => h2.after h1) R ctr cpy dest tgt legal X a (fun s i => fcstep_dr R X ctr cpy dest tgt legal a s i) (fun _ _ _ => by dr_rfl) s i   -- R96

theorem grun_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), DR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by dr_rfl
  | i :: is, s => (grun_dr R X ctr cpy dest tgt legal a is _).after (gstep_dr R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_dr (pl : Nat) (s : WG) : DR s (purge pl s) := by dr_rfl

theorem purgeFold_dr : ∀ (l : List Nat) (s : WG),
    DR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by dr_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_dr ps _).after ?_
    split <;> dr_rfl

theorem purgeAll_dr (s : WG) : DR s (purgeAll s) := purgeFold_dr _ s

theorem purgeFC_dr (R : Rules) (s : FC) : DR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_dr R (pcs s)).after (purgeAll_dr s.cc.c.ps.s)

theorem annFC_dr (R ctr cpy dest tgt legal X) (s : FC) :
    DR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · dr_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => DR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_dr _ X ctr cpy dest _ legal _ _).after ((trigC_dr _ _ _ _ _).after (DR.after (DR.same rfl rfl) h)))
      annFuel s.cc (by dr_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_dr (X : RCtx) (t : FC) {a : WG} (h : DR a t.cc.c.ps.s) : DR a (dnFC X t).cc.c.ps.s :=
  (show DR t.cc.c.ps.s (dnFC X t).cc.c.ps.s by dr_rfl).after h

theorem lstep_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    DR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · dr_rfl
  · split
    · apply (annFC_dr R ctr cpy dest tgt legal X _).after ((purgeFC_dr R _).after (dnFC_dr X _ _))
      exact (cmove_dr R X ctr cpy dest tgt legal _ _).after
        ((trigC_dr _ _ _ _ _).after (DR.same rfl rfl))
    · exact (annFC_dr R ctr cpy dest tgt legal X _).after ((purgeFC_dr R _).after (dnFC_dr X _ (gstep_dr R X ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM: over whole games with players leaving, for any inputs and any cards, the
delayed triggers at the end were there at the start or are new (uid ≥ the start counter) -/
theorem lrun_dr (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), DR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by dr_rfl
  | i :: is, s => (lrun_dr R ctr cpy dest tgt legal X a is _).after (lstep_dr R X ctr cpy dest tgt legal a s i)


/-- THEOREM (GAPS 303, whole games): a delayed trigger that is gone (its uid was handed out but
it is no longer waiting: fired once, "this turn" over, "for as long as" ended) is never waiting
again, whatever happens afterwards; only a NEW delayed trigger (a new uid, created by
EffI.delay later) can be waiting -/
theorem gone_never_returns (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (u : Nat)
    (hu : u < s.cc.c.ps.s.dfresh) (hg : u ∉ s.cc.c.ps.s.dels.map (·.uid)) :
    ∀ d ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.dels, d.uid ≠ u := by
  intro d hd he
  rcases (lrun_dr R ctr cpy dest tgt legal X a is s).2 d hd with h | h
  · exact hg (he ▸ h)
  · omega

/-- the delayed-trigger counter never goes down, so later triggers get new uids -/
theorem dfresh_mono (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    s.cc.c.ps.s.dfresh ≤ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.dfresh :=
  (lrun_dr R ctr cpy dest tgt legal X a is s).1

/-- THEOREM: a gone delayed trigger never fires again: in any later step that a delayed trigger
fires (trigC), it is one waiting then (so not the gone one) or one created by that very move -/
theorem gone_never_fires (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (u : Nat)
    (hu : u < s.cc.c.ps.s.dfresh) (hg : u ∉ s.cc.c.ps.s.dels.map (·.uid))
    (abil fx once pre) (cc : CC) (hcc : cc.c.ps.s = (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s)
    (w : Waiting (Nat × Nat)) (hw : w ∈ (trigC abil fx once pre cc).c.ps.s.pend) (hn : w ∉ cc.c.ps.s.pend)
    (noState : w ∉ stateTriggerWaits cc.c.ps.s
      (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)))
    (hc : w ∉ collect abil pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) (triggerEvents pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)))) :
    ∃ d, d.uid ≠ u ∧ w ∈ dfire d (devs (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) pre.evs.length d) := by
  obtain ⟨d, hd, hf⟩ := CR.DelayExpire.trigC_fires_only_alive abil fx once pre cc w hw hn noState hc
  refine ⟨d, ?_, hf⟩
  rcases hd with ⟨hd, _⟩ | ⟨hd, _⟩
  · rw [hcc] at hd; exact gone_never_returns R ctr cpy dest tgt legal X a is s u hu hg d hd
  · have h1 := CR.DelayExpire.numb_ge_any _ _ d hd
    have h2 := dfresh_mono R ctr cpy dest tgt legal X a is s
    rw [hcc] at h1; omega

end CR.DelsRun
