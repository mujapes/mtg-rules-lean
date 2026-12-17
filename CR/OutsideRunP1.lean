import CR.DelsRun
import CR.OutsideGame
import CR.GameMain
set_option linter.deprecated false
-- part 1 of CR.OutsideRun (lines 15-138 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.OutsideRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK


def OR (s s' : WG) : Prop := s'.g.outside.Sublist s.g.outside

theorem OR.same {s s' : WG} (h : s'.g.outside = s.g.outside) : OR s s' := by
  unfold OR; rw [h]; exact .refl _

theorem OR.of_keeps {s t : WG} (h : Lib.Keeps s t) : OR s t := OR.same h.outside

theorem OR.after {a b c : WG} (h2 : OR b c) (h1 : OR a b) : OR a c := List.Sublist.trans h2 h1

theorem OR.mid {a a' b b' : WG} (h : OR a' b') (e3 : b.g.outside = b'.g.outside)
    (e1 : a'.g.outside = a.g.outside) : OR a b := by
  unfold OR at *; rw [e3, ← e1]; exact h

theorem tapAll_out : ∀ (g : Game) (l : List Nat), (tapAll g l).outside = g.outside :=
  fun g l => (Lib.tapAll_gkeeps g l).outside

theorem step_out (g : Game) : (Gm.step g).outside = g.outside := by unfold Gm.step; split <;> rfl

theorem drawC_sub (X : RCtx) (ap : Nat) (g : Game) : (drawC X ap g).outside.Sublist g.outside := by
  unfold drawC; split
  · exact run_outside_sub _ g
  · unfold drawG; split <;> exact .refl _

theorem foldl_out {α : Type} (f : Game → α → Game) (hf : ∀ g a, (f g a).outside = g.outside) :
    ∀ (l : List α) (g : Game), (l.foldl f g).outside = g.outside
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_out f hf l, hf]

theorem primR_out (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).outside = g.outside :=
  (Lib.primR_gkeeps pick rs src g q).outside

theorem damageStepR_out (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).outside = g.outside :=
  (damageStepR_dkeeps X g ds asg).outside

theorem discardWithReplacement_out (g : Game) (pl id : Nat) :
    (discardWithReplacement g pl id).outside = g.outside := by
  refine (discardWithReplacement_fields g pl id).1.trans ?_
  rcases discardMove_cases g pl id with same | moved | ⟨card, _, _, mods, entered⟩
  · exact (congrArg Game.outside same).trans rfl
  · exact (congrArg Game.outside moved).trans (run_outside_eq _ _ (fun h => h))
  · exact (congrArg Game.outside entered).trans (castFallbackEnter_fields _ card mods).1

theorem discG_out (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : (discG R pl ids g).outside = g.outside := by
  have h1 : (discardTo R pl ids g).outside = g.outside :=
    foldl_out _ (fun h i => by split; exact discardWithReplacement_out h pl i; rfl) ids g
  unfold discG; dsimp only; split
  · exact h1
  · exact h1

theorem dropC_out (c : CS) : (dropC c).ps.s.g.outside = c.ps.s.g.outside := by
  show (c.ps.s.g.fcast.foldl dropOne c.ps.s.g).outside = _
  exact foldl_out _ (fun g f => (dropOne_fields g f).1) _ _

theorem discTeamG_out (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) :
    (discTeamG R ap ids g).1.outside = g.outside := by
  apply discTeamG_preserves R ap ids g (fun state => state.outside = g.outside) rfl
  · intro state pl h
    exact (foldl_out _ (fun g i => by split; exact discardWithReplacement_out g pl i; rfl) ids state).trans h
  · exact fun _ h => h

syntax "gout" : tactic
macro_rules | `(tactic| gout) => `(tactic| first | rfl | (split <;> gout) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack, GameValidStack.leaveRaw, GameValidStack.lsS, ReplStack.finishLeave_outside, ReplStack.fin, ReplStack.hookG, ReplStack.outG,
    moveStackObj, counterWG, attachT, attachG_out, attachPG_out, runPrims_out, moveFirst_out, moveBf_out, setTap_out,
    putOnto_out, step_out, tapAll_out, sacAll_outside, retAll_outside, exGy_outside, exileCastCosts_outside, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_out, discG_out, discTeamG_out] <;> gout))

macro "or_rfl" : tactic => `(tactic| (apply OR.same; gout))
macro "or_by " t:term : tactic => `(tactic| (apply OR.mid ($t) <;> gout))

/-! ## the window, resolution, priority -/

theorem wstepL_or (abil) (s : WG) : OR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact OR.same (step_out _)
  · or_rfl

theorem window_or (abil) (k a : Nat) (s : WG) : OR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => OR s t)
    (fun t ht => (wstepL_or abil t).after ht) s (by or_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_or (abil fx once pre) (cc : CC) : OR cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by or_rfl

theorem begT_or (abil p) (s : WG) {fx once mo} : OR s (begT abil p s fx once mo) := by or_rfl

theorem auraRes_or (ts ok x) (s : WG) : OR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> or_rfl

theorem resolveTop_or (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s))
    (k a : Nat) (s : WG) : OR s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · or_rfl
  · exact (window_or _ _ _ _).after ((hE _ _).after (OR.same rfl))

theorem gpass_or (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s)) (p : PS) :
    OR p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · or_rfl
  · split
    · or_rfl
    · or_by resolveTop_or abil eff hE _ _ _

theorem leaveStack_or (s : WG) (t : Nat) (z : Zone) : OR s (leaveStack s t z) := by or_rfl

theorem copyWG_or (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : OR s (copyWG s t c lastKnown) :=
  OR.of_keeps (Lib.copyWG_keeps s t c lastKnown)

theorem effOf_or (tbl : (Nat × Nat) → EffI) (x) (s : WG) : OR s (effOf tbl x s) := run_outside_sub (tbl x) s.g

theorem counterWG_or (s : WG) (t : Nat) : OR s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · or_rfl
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
  sxoRun_ind (OR) (fun _ => by or_rfl) (fun _ _ _ a b => b.after a) (fun _ => by or_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_or _ _ _
      · exact (show OR (leaveStack t q.1 .exile) _ by or_rfl).after (leaveStack_or _ _ _)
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
    · or_rfl
    · split
      · exact counterWG_or s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; or_rfl
  split
  · exact (auraRes_or _ _ _ _).after ((effF_or _ dest x _).after (show OR s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> or_rfl))
  · split <;> or_rfl

end CR.OutsideRun
