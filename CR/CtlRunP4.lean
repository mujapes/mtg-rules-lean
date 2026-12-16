import CR.OutsideRun
import CR.Assimilate
import CR.CtlRunP1
import CR.CtlRunP2
import CR.CtlRunP3
set_option linter.deprecated false
-- part 4 of CR.CtlRun (lines 369-514 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CtlRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem fcstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (OR) (fun _ => OR.same rfl) OR.after R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => OR.same rfl) (hpay := fun w pl e h => OR.same (payE_ctleffs pl e w.g h)) (h93 := fun _ _ _ => OR.same rfl)
    (cmove_or · X ctr cpy dest · legal) (trigC_or) (fun _ _ => by ck_rfl) (fun _ _ _ => by ck_rfl) (settleC_or R)
    (fun X' fs => advStepX_or R X' a fs) (landC_or R) (fun mv _ _ => by unfold preAct; split <;> ck_rfl)
    (fun _ => fun e he hl => discTeamG_ctl R _ _ _ e he (DDur.lasting_eot _ hl)) (fun _ => by ck_rfl) (fun _ _ _ _ => by ck_rfl) (fun _ => by ck_rfl)
    (fun R' fd alt nm sp ad gx pl n => OR.same (by obtain ⟨d, k, q, t, u, x, e⟩ := castMark_shape R' fd alt nm s.cc.c.ps.s.g sp ad gx; show (phyG pl n (xcMark R' nm (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx))).ctleffs = _; rw [show ∀ g, (phyG pl n g).ctleffs = g.ctleffs from fun g => by unfold phyG; split <;> rfl]; show (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx).ctleffs = _; rw [e])) (fun _ _ _ _ _ _ => OR.same (by show (moveFirst _ _ _).ctleffs = _; exact moveFirst_ctl _ _ _)) (fun _ _ => OR.same (specialActionPayLife_dkeeps _ _ _).ctleffs)
    (fun w player id => OR.same (bringOut_ctl w.g player (fun card => card.p.id == id) .hand))
    (fun w player id => OR.same (discardWithReplacement_ctl w.g player id))

/-- whole games in the rules' turn order keep OR -/
theorem fcrun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ck_rfl
  | i :: is, s => (fcrun_or R X ctr cpy dest tgt legal a is _).after (fcstep_or R X ctr cpy dest tgt legal a s i)

theorem gstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · ck_rfl
  · split
    · ck_by fcstep_or R X ctr cpy dest tgt legal a s _
    · ck_by GameValidAll.fcstepF_relW (OR) (fun _ => OR.same rfl) OR.after R ctr cpy dest tgt legal X a (fun s i => fcstep_or R X ctr cpy dest tgt legal a s i) (fun _ _ _ => by ck_rfl) s i   -- R96

theorem grun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ck_rfl
  | i :: is, s => (grun_or R X ctr cpy dest tgt legal a is _).after (gstep_or R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_or (pl : Nat) (s : WG) : OR s (purge pl s) := by ck_rfl

theorem purgeFold_or : ∀ (l : List Nat) (s : WG),
    OR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by ck_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_or ps _).after ?_
    split <;> ck_rfl

theorem purgeAll_or (s : WG) : OR s (purgeAll s) := purgeFold_or _ s

theorem purgeFC_or (R : Rules) (s : FC) : OR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_or R (pcs s)).after (purgeAll_or s.cc.c.ps.s)

theorem annFC_or (R ctr cpy dest tgt legal X) (s : FC) :
    OR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · ck_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => OR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_or _ X ctr cpy dest _ legal _ _).after ((trigC_or _ _ _ _ _).after (OR.after (OR.same rfl) h)))
      annFuel s.cc (by ck_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_or (X : RCtx) (t : FC) {a : WG} (h : OR a t.cc.c.ps.s) : OR a (dnFC X t).cc.c.ps.s :=
  (show OR t.cc.c.ps.s (dnFC X t).cc.c.ps.s by ck_rfl).after h

theorem lstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · ck_rfl
  · split
    · apply (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (dnFC_or X _ _))
      exact OR.mid ((cmove_or R X ctr cpy dest tgt legal _ _).after (trigC_or _ _ _ _ _)) rfl (dropC_ctl _)
    · exact (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (dnFC_or X _ (gstep_or R X ctr cpy dest tgt legal a s i)))


theorem lrun_or (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ck_rfl
  | i :: is, s => (lrun_or R ctr cpy dest tgt legal X a is _).after (lstep_or R X ctr cpy dest tgt legal a s i)

/-- 613.1b in the loop: at the end of every input (purgeFC = ctlW before the settle window) each
permanent's stored controller, which every rule reads (Perm.ctrl), is the live layer-2 value -/
theorem ctlW_sync (s : WG) (o : GO) (ho : o ∈ (ctlW s).g.objs) (hb : o.zone = .battlefield) :
    ∃ x ∈ s.g.objs, x.p.id = o.p.id ∧ o.p.ctrl = ctlLive s.g x := by
  obtain ⟨x, hx, rfl⟩ := mem_setCtl ho
  have hz : x.zone = .battlefield := by rw [← (ctlO_keep s.g x).2.1]; exact hb
  exact ⟨x, hx, (ctlO_keep s.g x).1.symm, CR.Assimilate.ctlO_ctrl s.g x hz⟩


/-- 302.6 (GAPS 135 residual): a permanent whose controller changes in layer 2 is summoning sick
(its new controller has not controlled it continuously since their most recent turn began) -/
theorem ctl_change_sick (g : Game) (o : GO) (hb : o.zone = .battlefield) (hc : ctlLive g o ≠ o.p.ctrl) :
    (ctlO g o).p.has SB.Flag.sick = true := by
  unfold ctlO; rw [if_pos (by simp [hb])]; dsimp only
  rw [if_neg (by simpa using hc)]
  simp [SB.Perm.setF, SB.Perm.has, Nat.testBit_or]

/-- whole games keep every lasting control record -/
theorem lrun_ctl (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (e : Nat × Nat × DDur)
    (he : e ∈ s.cc.c.ps.s.g.ctleffs) (hl : e.2.2.lasting = true) :
    e ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.ctleffs :=
  lrun_or R ctr cpy dest tgt legal X a is s e he hl

/-- MAIN (GAPS 135, 701.72a + 611.2a + 613.7 over whole games): once a player pl has assimilated
permanent t (its record (t, pl, game) is in the game), then after ANY inputs the record is still
there, and an object o with id t (= the same permanent: leaving the battlefield gives a new id,
400.7) is controlled by pl in layer 2 unless a newer control effect names it — whatever the
cards, players, choices or turns. -/
theorem assim_stays (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (pl : Nat) (o : GO)
    (he : (o.p.id, pl, DDur.game) ∈ s.cc.c.ps.s.g.ctleffs) :
    let g := (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g
    (o.p.id, pl, DDur.game) ∈ g.ctleffs ∧
    ∀ pre post, g.ctleffs = pre ++ [(o.p.id, pl, DDur.game)] ++ post → (∀ e ∈ post, e.1 ≠ o.p.id) →
      ctlIn g pl = true → lsAllC g = [] → ctlLive g o = pl :=
  ⟨lrun_ctl R ctr cpy dest tgt legal X a is s _ he rfl,
   fun pre post hc hp hi hs => Assimilate.ctlL_last _ o pre post pl .game hc rfl hp hi hs⟩

/-- the same from the assimilate effect itself: right after `assim` resolves in a state of the
loop, every later state keeps pl's control record for t -/
theorem assim_run_stays (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (typeOf : Nat → Option Nat) (borg src t pl : Nat) (g0 : Game)
    (hs : s.cc.c.ps.s.g = (Assimilate.assim typeOf borg src t pl).run g0) (hl : liveP g0 pl = true)
    (active : phasedEffectTarget g0 t = false) :
    (t, pl, DDur.game) ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.ctleffs :=
  lrun_ctl R ctr cpy dest tgt legal X a is s _
    (by rw [hs, (Assimilate.assim_records typeOf borg src t pl g0 hl active).1]; simp) rfl

end CR.CtlRun
