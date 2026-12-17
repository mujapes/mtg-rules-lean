import CR.DelsRun
import CR.TargetEvents
set_option linter.deprecated false
-- part 1 of CR.AnnRun (lines 20-178 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.AnnRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents


/-- t extends s's trigger log; once the count is in range it only goes up and stays in range -/
def AR (s t : WG) : Prop :=
  s.plog <+: t.plog ∧ (s.ann ≤ s.plog.length → s.ann ≤ t.ann ∧ t.ann ≤ t.plog.length)

theorem AR.same {s s' : WG} (h1 : s'.plog = s.plog) (h2 : s'.ann = s.ann) : AR s s' :=
  ⟨h1 ▸ List.prefix_refl _, fun h => ⟨h2 ▸ Nat.le_refl _, by rw [h1, h2]; exact h⟩⟩

theorem AR.of_keeps {s t : WG} (h : Lib.Keeps s t) : AR s t := AR.same h.plog h.ann

macro "ar_rfl" : tactic => `(tactic| exact AR.same rfl rfl)

theorem AR.mid {a a' b b' : WG} (h : AR a' b') (e3 : b.plog = b'.plog) (e4 : b.ann = b'.ann)
    (e1 : a'.plog = a.plog) (e2 : a'.ann = a.ann) : AR a b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [e3, ← e1]; exact h1, fun h => ?_⟩
  rw [← e1, ← e2] at h; rw [e3, e4, ← e2]; exact h2 h

macro "ar_by " t:term : tactic => `(tactic| (apply AR.mid ($t) <;> rfl))

theorem AR.after {a b c : WG} (h2 : AR b c) (h1 : AR a b) : AR a c := by
  refine ⟨h1.1.trans h2.1, fun h => ?_⟩
  have r1 := h1.2 h
  have r2 := h2.2 r1.2
  exact ⟨Nat.le_trans r1.1 r2.1, r2.2⟩

/-- annW: the count moves up to the log length -/
theorem annW_ar (tgt legal) (cc : CC) : AR cc.c.ps.s (annW tgt legal cc).c.ps.s :=
  ⟨List.prefix_refl _, fun h => ⟨h, Nat.le_refl _⟩⟩

/-! ## the window, resolution, priority -/

theorem wstepL_ar (abil) (s : WG) : AR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · ar_rfl
  · ar_rfl

theorem window_ar (abil) (k a : Nat) (s : WG) : AR s (window (wsys abil) k a s) := by
  have := sbaFix_log abil s
  refine ⟨?_, fun h => ?_⟩
  · show s.plog <+: (sbaFix (wsys abil).toSBASys s).plog ++ _
    rw [this.1]; exact List.prefix_append _ _
  · show s.ann ≤ (sbaFix (wsys abil).toSBASys s).ann ∧ (sbaFix (wsys abil).toSBASys s).ann ≤
      ((sbaFix (wsys abil).toSBASys s).plog ++ _).length
    rw [this.1, this.2, List.length_append]; omega

theorem trigC_ar (abil fx once pre) (cc : CC) : AR cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by ar_rfl

theorem begT_ar (abil p) (s : WG) {fx once mo} : AR s (begT abil p s fx once mo) := by
  unfold begT; ar_rfl

theorem auraRes_ar (ts ok x) (s : WG) : AR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> ar_rfl

theorem resolveTop_ar (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, AR s (eff x s))
    (k a : Nat) (s : WG) : AR s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · ar_rfl
  · exact (window_ar _ _ _ _).after ((hE _ _).after (AR.same rfl rfl))

theorem gpass_ar (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, AR s (eff x s)) (p : PS) :
    AR p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · ar_rfl
  · split
    · ar_rfl
    · ar_by resolveTop_ar abil eff hE _ _ _

theorem leaveStack_ar (s : WG) (t : Nat) (z : Zone) : AR s (leaveStack s t z) := by ar_rfl

theorem copyWG_ar (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : AR s (copyWG s t c lastKnown) :=
  AR.of_keeps (Lib.copyWG_keeps s t c lastKnown)

theorem effOf_ar (tbl : (Nat × Nat) → EffI) (x) (s : WG) : AR s (effOf tbl x s) := by ar_rfl

theorem counterWG_ar (s : WG) (t : Nat) : AR s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · ar_rfl
  · split <;> ar_rfl

theorem effC_ar (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : AR s (effC tbl x s) := by
  unfold effC; split
  · ar_rfl
  · exact (counterWG_ar _ _).after (effOf_ar _ x s)

theorem effCC_ar (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    AR s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (AR s)
      (fun t c lastKnown _ h => (copyWG_ar t _ (some c) lastKnown).after h) (effC_ar _ x s)
  · exact (copyWG_ar _ _ _).after (effC_ar _ x s)

theorem sxoRun_ar (s : WG) : AR s (sxoRun s) :=
  sxoRun_ind (AR) (fun _ => by ar_rfl) (fun _ _ _ a b => b.after a) (fun _ => by ar_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_ar _ _ _
      · exact (show AR (leaveStack t q.1 .exile) _ by ar_rfl).after (leaveStack_ar _ _ _)
    · exact leaveStack_ar _ _ _) s

theorem effF_ar (tbl dest) (x) (s : WG) : AR s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, AR] using
      (leaveStack_ar (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_ar _).after (effCC_ar tbl x s))
  · exact (sxoRun_ar _).after (effCC_ar tbl x s)

theorem effT0_ar (tbl dest tgt legal) (x) (s : WG) : AR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · ar_rfl
    · split
      · exact counterWG_ar s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; ar_rfl
  split
  · exact (auraRes_ar _ _ _ _).after ((effF_ar _ dest x _).after (show AR s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> ar_rfl))
  · split <;> ar_rfl

theorem effT_ar (tbl dest tgt legal) (x) (s : WG) : AR s (effT tbl dest tgt legal x s) :=
  effT0_ar tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_ar (cost sorc mp) (c : CS) (pl i : Nat) : AR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s :=
  AR.of_keeps (Lib.cast_keeps cost sorc mp c pl i)

theorem activate_ar (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : AR c.ps.s (activate abil m c pl src k cs).ps.s :=
  AR.of_keeps (Lib.activate_keeps abil m c pl src k cs)

theorem activateMana_ar (mab paying) (c : CS) (pl src k : Nat) :
    AR c.ps.s (activateMana mab paying c pl src k).ps.s :=
  AR.of_keeps (Lib.activateMana_keeps mab paying c pl src k)

theorem move_ar (R : Rules) (m : Move) (c : CS) : AR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; ar_rfl; (unfold xsCast; split; ar_by cast_ar _ _ _ c pl i; ar_by cast_ar _ _ _ c pl i))
  | act pl src k cs => ar_by activate_ar _ _ c pl src k cs
  | mana pl src k paying => ar_by activateMana_ar _ _ c pl src k
  | pass => ar_by gpass_ar _ _ _ (fun x s => effOf_ar R.eff x s) c.ps

theorem tmove_ar (R : Rules) (m : TMove) (c : CS) : AR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => ar_by move_ar R m c
  | check k active => ar_by window_ar R.abil k active _
  | _ => ar_rfl

theorem tmoveT_ar (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    AR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : AR c.ps.s (wardPay R c).ps.s := by
      rcases wardPay_cases R c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e] <;> ar_rfl
    exact (gpass_ar _ _ _ (fun x s => effT_ar _ dest tgt legal x s) (wardPay R c).ps).after hw
  · ar_by tmove_ar R _ c

theorem tplayT_ar (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), AR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by ar_rfl
  | m :: ms, c => (tplayT_ar R ctr cpy dest tgt legal ms _).after (tmoveT_ar R ctr cpy dest tgt legal m c)

end CR.AnnRun
