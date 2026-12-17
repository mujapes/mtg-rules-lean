import CR.OutsideRun
import CR.Assimilate
import CR.CtlRunP1
set_option linter.deprecated false
-- part 2 of CR.CtlRun (lines 141-264 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CtlRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem enter_ctl (p : TurnPos) (g : Game) : ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (enter p g).ctleffs := by
  intro e he hl; unfold enter; split
  · exact he
  · unfold drawG; split <;> exact he
  · exact List.mem_filter.2 ⟨he, by simp [hl]⟩
  · exact he

theorem foldl_ctl {α : Type} (f : Game → α → Game) (hf : ∀ g a, (f g a).ctleffs = g.ctleffs) :
    ∀ (l : List α) (g : Game), (l.foldl f g).ctleffs = g.ctleffs
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_ctl f hf l, hf]

theorem primR_ctl (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).ctleffs = g.ctleffs :=
  (Lib.primR_gkeeps pick rs src g q).ctleffs

theorem damageStepR_ctl (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).ctleffs = g.ctleffs :=
  (damageStepR_dkeeps X g ds asg).ctleffs

theorem cleanupG_keeps (g : Game) : ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (cleanupG g).ctleffs :=
  fun e he hl => List.mem_filter.2 ⟨he, by simp [hl]⟩

theorem discardWithReplacement_ctl (g : Game) (pl id : Nat) :
    (discardWithReplacement g pl id).ctleffs = g.ctleffs := by
  refine (discardWithReplacement_fields g pl id).2.1.trans ?_
  rcases discardMove_cases g pl id with same | moved | ⟨card, _, _, mods, entered⟩
  · exact (congrArg Game.ctleffs same).trans rfl
  · exact (congrArg Game.ctleffs moved).trans (run_ctl_eq _ _ (fun h => h))
  · exact (congrArg Game.ctleffs entered).trans (castFallbackEnter_fields _ card mods).2.1

theorem discG_ctl (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (discG R pl ids g).ctleffs := by
  have h1 : (discardTo R pl ids g).ctleffs = g.ctleffs :=
    foldl_ctl _ (fun h i => by split; exact discardWithReplacement_ctl h pl i; rfl) ids g
  intro e he hl
  unfold discG; dsimp only; split
  · rw [h1]; exact he
  · exact cleanupG_keeps _ e (by rw [h1]; exact he) hl

theorem discTeamG_ctl (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) :
    ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (discTeamG R ap ids g).1.ctleffs := by
  intro e he hl
  apply discTeamG_preserves R ap ids g (fun state => e ∈ state.ctleffs) he
  · intro state pl h
    have hd : (discardTo R pl ids state).ctleffs = state.ctleffs :=
      foldl_ctl _ (fun g i => by split; exact discardWithReplacement_ctl g pl i; rfl) ids state
    simpa [hd] using h
  · exact fun state h => cleanupG_keeps state e h hl

theorem dropC_ctl (c : CS) : (dropC c).ps.s.g.ctleffs = c.ps.s.g.ctleffs := by
  show (c.ps.s.g.fcast.foldl dropOne c.ps.s.g).ctleffs = _
  exact foldl_ctl _ (fun g f => (dropOne_fields g f).2.1) _ _

syntax "gctl" : tactic
macro_rules | `(tactic| gctl) => `(tactic| first | rfl | (split <;> gctl) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack, GameValidStack.leaveRaw, GameValidStack.lsS, ReplStack.finishLeave_ctleffs, ReplStack.fin, ReplStack.hookG, ReplStack.outG,
    moveStackObj, counterWG, attachT, attachG_ctl, attachPG_ctl, runPrims_ctl, moveFirst_ctl, moveBf_ctl, setTap_ctl,
    putOnto_ctl, step_ctl, tapAll_ctl, sacAll_ctleffs, retAll_ctleffs, exGy_ctleffs, exileCastCosts_ctleffs, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_ctl] <;> gctl))

macro "ck_rfl" : tactic => `(tactic| (apply OR.same; gctl))
macro "ck_by " t:term : tactic => `(tactic| (apply OR.mid ($t) <;> gctl))

/-! ## the window, resolution, priority -/

theorem wstepL_or (abil) (s : WG) : OR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact OR.same (step_ctl _)
  · ck_rfl

theorem window_or (abil) (k a : Nat) (s : WG) : OR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => OR s t)
    (fun t ht => (wstepL_or abil t).after ht) s (by ck_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_or (abil fx once pre) (cc : CC) : OR cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by
  intro e he hl
  simp only [trigC, GameValidAll.phEnd, List.mem_filter]
  refine ⟨he, ?_⟩
  rcases e with ⟨a, b, d⟩; cases d <;> simp_all [DDur.lasting, DDur.on]

theorem begT_or (abil p) (s : WG) {fx once mo} : OR s (begT abil p s fx once mo) := by ck_rfl

theorem auraRes_or (ts ok x) (s : WG) : OR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> ck_rfl

theorem resolveTop_or (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s))
    (k a : Nat) (s : WG) : OR s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · ck_rfl
  · exact (window_or _ _ _ _).after ((hE _ _).after (OR.same rfl))

theorem gpass_or (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s)) (p : PS) :
    OR p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · ck_rfl
  · split
    · ck_rfl
    · ck_by resolveTop_or abil eff hE _ _ _

theorem leaveStack_or (s : WG) (t : Nat) (z : Zone) : OR s (leaveStack s t z) := by
  obtain ⟨_, moved⟩ := leaveStack_eq s t z
  rw [moved]
  apply OR.sub
  intro row hr
  apply moveStackObj_ctl_keeps
  have unchanged : (lsS s t z).g.ctleffs = s.g.ctleffs := by
    rfl
  simpa only [unchanged] using hr

theorem copyWG_or (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : OR s (copyWG s t c lastKnown) :=
  OR.of_keeps (Lib.copyWG_keeps s t c lastKnown)

theorem effOf_or (tbl : (Nat × Nat) → EffI) (x) (s : WG) : OR s (effOf tbl x s) := OR.sub (run_ctl_sub (tbl x) s.g)

theorem counterWG_or (s : WG) (t : Nat) : OR s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · ck_rfl
  · split <;> exact leaveStack_or _ _ _

theorem effC_or (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : OR s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_or _ x s
  · refine OR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_or _ x s)
    exact counterWG_or _ _

theorem effCC_or (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    OR s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (OR s)
      (fun t c lastKnown _ h => (copyWG_or t _ (some c) lastKnown).after h) (effC_or _ x s)
  · exact (copyWG_or _ _ _).after (effC_or _ x s)

theorem sxoRun_or (s : WG) : OR s (sxoRun s) :=
  sxoRun_ind (OR) (fun _ => by ck_rfl) (fun _ _ _ a b => b.after a) (fun _ => by ck_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_or _ _ _
      · exact (show OR (leaveStack t q.1 .exile) _ by ck_rfl).after (leaveStack_or _ _ _)
    · exact leaveStack_or _ _ _) s

theorem effF_or (tbl dest) (x) (s : WG) : OR s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, OR] using
      (leaveStack_or (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_or _).after (effCC_or tbl x s))
  · exact (sxoRun_or _).after (effCC_or tbl x s)

theorem effT0_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · ck_rfl
    · split
      · exact counterWG_or s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; ck_rfl
  split
  · exact (auraRes_or _ _ _ _).after ((effF_or _ dest x _).after (show OR s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> ck_rfl))
  · split
    · exact leaveStack_or _ _ _
    · ck_rfl

theorem effT_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT tbl dest tgt legal x s) :=
  effT0_or tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_or (cost sorc mp) (c : CS) (pl i : Nat) : OR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s :=
  OR.of_keeps (Lib.cast_keeps cost sorc mp c pl i)

end CR.CtlRun
