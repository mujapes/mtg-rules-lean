import CR.ReplNG
import CR.OutsideRun
import CR.Cascade
import CR.FcastRunP1
set_option linter.deprecated false
-- part 2 of CR.FcastRun (lines 167-309 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.FcastRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK CR.OutsideRun
variable {P : Pm → Prop}

theorem primR_fc (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).fcast = g.fcast :=
  (Lib.primR_gkeeps pick rs src g q).fcast

theorem damageStepR_fc (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).fcast = g.fcast :=
  (damageStepR_dkeeps X g ds asg).fcast

theorem first_fc (q : GO → Bool) (z : Zone) (g : Game) : ((EffI.first q z).run g).fcast = g.fcast := by
  simp only [EffI.run]; split; rfl; exact (entZ_fcast _ _ _).trans (moveFirst_fc _ _ _)

theorem discardWithReplacement_fc (g : Game) (pl i : Nat) :
    (discardWithReplacement g pl i).fcast = g.fcast := by
  refine (discardWithReplacement_fields g pl i).2.2.1.trans ?_
  rcases discardMove_cases g pl i with same | moved | ⟨card, _, _, mods, entered⟩
  · exact (congrArg Game.fcast same).trans rfl
  · exact (congrArg Game.fcast moved).trans (first_fc _ _ _)
  · refine (congrArg Game.fcast entered).trans ?_
    unfold castFallbackEnter
    obtain ⟨ext, e⟩ := ReplStack.fin_eq (discWb g pl i) mods _
    rw [e]; rfl

private theorem discardTo_fc (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) :
    (discardTo R pl ids g).fcast = g.fcast := by
  unfold discardTo
  exact foldl_fc _ (fun h i => by split; exact discardWithReplacement_fc h pl i; rfl) ids g

theorem discG_fc (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : (discG R pl ids g).fcast = g.fcast := by
  unfold discG; dsimp only; split
  · exact discardTo_fc R pl ids g
  · exact discardTo_fc R pl ids g

theorem discTeamG_fc (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) :
    (discTeamG R ap ids g).1.fcast = g.fcast := by
  apply discTeamG_preserves R ap ids g (fun state => state.fcast = g.fcast) rfl
  · exact fun state pl h => (discardTo_fc R pl ids state).trans h
  · exact fun _ h => h

theorem skipX_ng (R : Rules) (s : FC) (X : RCtx) (hX : DrawNG P X) : DrawNG P (skipX R s X) := by
  unfold skipX; split
  · refine ⟨?_, hX.2⟩; intro g ap e he; simp only [Option.some.injEq] at he; subst he; trivial
  · exact ⟨ReplKeep.drawWith_all (NG P) _ hX.1 (fun ap => ReplKeep.replT_NG P _ trivial), hX.2⟩

syntax "gfc" : tactic
macro_rules | `(tactic| gfc) => `(tactic| first | rfl | (split <;> gfc) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack, GameValidStack.leaveRaw, GameValidStack.lsS, ReplStack.finishLeave_fcast, ReplStack.fin, ReplStack.hookG, ReplStack.outG,
    moveStackObj, counterWG, attachT, attachG_fc, attachPG_fc, runPrims_fc, moveFirst_fc, moveBf_fc, setTap_fc,
    putOnto_fc, step_fc, tapAll_fc, sacAll_fcast, retAll_fcast, exGy_fcast, exileCastCosts_fcast, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_fc, discG_fc, discTeamG_fc] <;> gfc))

macro "fr_rfl" : tactic => `(tactic| (apply FR.same; gfc))
macro "fr_by " t:term : tactic => `(tactic| (apply FR.mid ($t) <;> gfc))
macro "fr_byL " t:term : tactic => `(tactic| (apply FR.mid ($t) <;> first | gfc | assumption))

/-! ## the window, resolution, priority -/

theorem wstepL_fr (abil) (s : WG) : FR P s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact FR.same (step_fc _)
  · fr_rfl

theorem window_fr (abil) (k a : Nat) (s : WG) : FR P s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => FR P s t)
    (fun t ht => (wstepL_fr abil t).after ht) s (by fr_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_fr (abil fx once pre) (cc : CC) : FR P cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by fr_rfl

theorem begT_fr (abil p) (s : WG) {fx once mo} : FR P s (begT abil p s fx once mo) := by fr_rfl

theorem auraRes_fr (ts ok x) (s : WG) : FR P s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> fr_rfl

theorem resolveTop_fr (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, FR P s (eff x s))
    (k a : Nat) (s : WG) : FR P s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · fr_rfl
  · exact (window_fr _ _ _ _).after ((hE _ _).after (FR.same rfl))

theorem gpass_fr (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, FR P s (eff x s)) (p : PS) :
    FR P p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · fr_rfl
  · split
    · fr_rfl
    · fr_by resolveTop_fr abil eff hE _ _ _

theorem leaveStack_fr (s : WG) (t : Nat) (z : Zone) : FR P s (leaveStack s t z) := by fr_rfl

theorem copyWG_fr (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : FR P s (copyWG s t c lastKnown) := by
  unfold copyWG; split <;> first | fr_rfl | (split <;> fr_rfl)

theorem effOf_fr (tbl : (Nat × Nat) → EffI) (hT : ∀ y, NG P (tbl y)) (x) (s : WG) : FR P s (effOf tbl x s) := run_fc (tbl x) s.g (hT x)

theorem counterWG_fr (s : WG) (t : Nat) : FR P s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · fr_rfl
  · split <;> exact leaveStack_fr _ _ _

theorem effC_fr (tbl : (Nat × Nat) → EffI × Option Nat) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_fr _ hT x s
  · refine FR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_fr _ hT x s)
    exact counterWG_fr _ _

theorem effCC_fr (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) :
    FR P s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ ((FR P) s)
      (fun t c lastKnown _ h => (copyWG_fr t _ (some c) lastKnown).after h) (effC_fr (fun y => ((tbl y).1, (tbl y).2.1)) hT x s)
  · exact (copyWG_fr _ _ _).after (effC_fr (fun y => ((tbl y).1, (tbl y).2.1)) hT x s)

theorem sxoRun_fr (s : WG) : FR P s (sxoRun s) :=
  sxoRun_ind (FR P) (fun _ => by fr_rfl) (fun _ _ _ a b => b.after a) (fun _ => by fr_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_fr _ _ _
      · exact (show FR P (leaveStack t q.1 .exile) _ by fr_rfl).after (leaveStack_fr _ _ _)
    · exact leaveStack_fr _ _ _) s

theorem effF_fr (tbl dest) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, FR] using
      (leaveStack_fr (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_fr _).after (effCC_fr tbl hT x s))
  · exact (sxoRun_fr _).after (effCC_fr tbl hT x s)

theorem effT0_fr (tbl dest tgt legal) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · fr_rfl
    · split
      · exact counterWG_fr s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; fr_rfl
  split
  · have safeRef (y : Nat × Nat) : NG P (refTbl s.g tbl y).1 := by
      unfold refTbl
      split
      · trivial
      · exact mask_NG _ _ _ (hT y)
    exact (auraRes_fr _ _ _ _).after ((effF_fr _ dest (fun y => mask_NG _ _ _ (safeRef y)) x _).after (show FR P s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> fr_rfl))
  · split <;> fr_rfl

theorem effT_fr (tbl dest tgt legal) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effT tbl dest tgt legal x s) :=
  effT0_fr tbl dest (tgtE s tgt) legal hT x s

/-! ## player moves -/

theorem cast_fr (cost sorc mp) (c : CS) (pl i : Nat) : FR P c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split
  · fr_rfl
  · intro x hx; exact .inl (List.mem_filter.mp hx).1

theorem activate_fr (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : FR P c.ps.s (activate abil m c pl src k cs).ps.s :=
by
  refine activate_ind abil m c pl src k cs (fun c' => FR P c.ps.s c'.ps.s) (FR.same rfl) ?_ ?_
  · rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    · exact FR.same rfl
    · exact FR.same (selfCost_ind (fun g' => g'.fcast = c.ps.s.g.fcast) _ _ _ _ rfl (fun z => by
          rcases moveActivationSource_cases c.ps.s.g (selfQ a pl src) z with same | moved | ⟨o, _, _, entered⟩
          · rw [same, recordDiscard_same]
          · rw [moved]; exact moveFirst_fc _ _ _
          · rw [entered]; rfl) rfl)
  intro a g0 p' hq
  obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
  apply FR.same
  show (xPay _ _ _ _ (crewRec (exhMark (sacAll (sacSelf (loyG (tapAll _ _) _ _) _ _) _) _ _ _ _) _ _ _)).fcast = _
  rw [show ∀ (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game), (xPay a pl src cs g).fcast = g.fcast from fun a pl src cs g => by obtain ⟨f, e, _⟩ := xPay_shape a pl src cs g; rw [e]]
  rw [show ∀ g src a cs, (crewRec g src a cs).fcast = g.fcast from fun _ _ _ _ => rfl, exhMark_fcast, sacAll_fcast, sacSelf_fcast]
  rw [loyG_fcast]
  rw [tapAll_fc]
  split
  · exact setTap_fc _ _ _
  · split
    · exact setTap_fc _ _ _
    · rfl

theorem activateMana_fr (mab paying) (c : CS) (pl src k : Nat) :
    FR P c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  fr_rfl

theorem move_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (m : Move) (c : CS) : FR P c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; fr_rfl; (unfold xsCast; split; fr_by cast_fr _ _ _ c pl i; fr_by cast_fr _ _ _ c pl i))
  | act pl src k cs => fr_by activate_fr _ _ c pl src k cs
  | mana pl src k paying => fr_by activateMana_fr _ _ c pl src k
  | pass => fr_by gpass_fr _ _ _ (fun x s => effOf_fr R.eff hR x s) c.ps

end CR.FcastRun
