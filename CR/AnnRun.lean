import CR.DelsRun
import CR.TargetEvents
set_option linter.deprecated false
/-!
# 603.3d whole games: the trigger log only grows, each trigger announces exactly once

WG.plog logs every triggered ability put on the stack (the 117.5 window appends what it puts);
WG.ann counts how many of them have announced their targets (annW sets it to the log length).
Every step of the loop either copies these fields, appends to the log (window) or moves the
count up to the log length (annW). So over any whole game (lrun: any inputs, cards, choices):
* `lrun_ar`: the log at the start is a prefix of the log at the end, and (while ann ≤ log length,
  true from a fresh game) the count only goes up and never passes the log length
* `announced_stays`: an entry once announced stays at the same place in the log and stays
  announced for the rest of the game; announcement batches (`annEvs` = log after ann) are disjoint
* `lrun_all_announced` (AnnounceLoop): with announce chains that end, after every input with
  priority to give, the whole log has announced: so every trigger announces exactly once
-/
namespace CR.AnnRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents

/-- t extends s's trigger log; once the count is in range it only goes up and stays in range -/
def AR (s t : WG) : Prop :=
  s.plog <+: t.plog ∧ (s.ann ≤ s.plog.length → s.ann ≤ t.ann ∧ t.ann ≤ t.plog.length)

theorem AR.same {s s' : WG} (h1 : s'.plog = s.plog) (h2 : s'.ann = s.ann) : AR s s' :=
  ⟨h1 ▸ List.prefix_refl _, fun h => ⟨h2 ▸ Nat.le_refl _, by rw [h1, h2]; exact h⟩⟩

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
  · show s.plog <+: (sbaFix (wsys abil).toSBASys s).plog ++ (sbaFix (wsys abil).toSBASys s).pend
    rw [this.1]; exact List.prefix_append _ _
  · show s.ann ≤ (sbaFix (wsys abil).toSBASys s).ann ∧ (sbaFix (wsys abil).toSBASys s).ann ≤
      ((sbaFix (wsys abil).toSBASys s).plog ++ (sbaFix (wsys abil).toSBASys s).pend).length
    rw [this.1, this.2, List.length_append]; omega

theorem trigC_ar (abil pre) (cc : CC) : AR cc.c.ps.s (trigC abil pre cc).c.ps.s := by ar_rfl

theorem begT_ar (abil p) (s : WG) : AR s (begT abil p s) := by
  unfold begT; ar_rfl

theorem auraRes_ar (ts ok x) (s : WG) : AR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> ar_rfl

theorem resolveTop_ar (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, AR s (eff x s))
    (k a : Nat) (s : WG) : AR s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · ar_rfl
  · exact (window_ar _ _ _ _).after ((hE _ _).after (AR.same rfl rfl))

theorem gpass_ar (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, AR s (eff x s)) (p : PS) :
    AR p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · ar_rfl
  · split
    · ar_rfl
    · ar_by resolveTop_ar abil eff hE _ _ _

theorem leaveStack_ar (s : WG) (t : Nat) (z : Zone) : AR s (leaveStack s t z) := by ar_rfl

theorem copyWG_ar (s : WG) (t : Nat) (c : Option Nat) : AR s (copyWG s t c) := by
  unfold copyWG; split <;> ar_rfl

theorem effOf_ar (tbl : (Nat × Nat) → EffI) (x) (s : WG) : AR s (effOf tbl x s) := by ar_rfl

theorem effC_ar (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : AR s (effC tbl x s) := by
  unfold effC; split
  · ar_rfl
  · first | ar_rfl | (unfold counterWG; split <;> ar_rfl)

theorem effCC_ar (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    AR s (effCC tbl x s) := by
  unfold effCC; split
  · ar_by effC_ar _ x s
  · exact (copyWG_ar _ _ _).after (effC_ar _ x s)

theorem effF_ar (tbl dest) (x) (s : WG) : AR s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_ar _ _ _).after (effCC_ar tbl x s)
  · ar_by effCC_ar tbl x s

theorem effT0_ar (tbl dest tgt legal) (x) (s : WG) : AR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · ar_rfl
    · split
      · exact leaveStack_ar _ _ _
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; ar_rfl
  split
  · exact (auraRes_ar _ _ _ _).after (effF_ar _ dest x s)
  · split <;> ar_rfl

theorem effT_ar (tbl dest tgt legal) (x) (s : WG) : AR s (effT tbl dest tgt legal x s) :=
  effT0_ar tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_ar (cost sorc mp) (c : CS) (pl i : Nat) : AR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split <;> ar_rfl

theorem activate_ar (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : AR c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  ar_rfl

theorem activateMana_ar (mab paying) (c : CS) (pl src k : Nat) :
    AR c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  split; · ar_rfl
  ar_rfl

theorem move_ar (R : Rules) (m : Move) (c : CS) : AR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => ar_by cast_ar _ _ _ c pl i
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
      rcases wardPay_cases R c with e | ⟨x, rest, P, _, _, _, _, _, e⟩ <;> rw [e] <;> ar_rfl
    exact (gpass_ar _ _ _ (fun x s => effT_ar _ dest tgt legal x s) (wardPay R c).ps).after hw
  · ar_by tmove_ar R _ c

theorem tplayT_ar (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), AR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by ar_rfl
  | m :: ms, c => (tplayT_ar R ctr cpy dest tgt legal ms _).after (tmoveT_ar R ctr cpy dest tgt legal m c)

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
    ar_by tmoveT_ar R ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap => ar_by window_ar R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> ar_rfl

/-- the combat loop keeps AR (no delayed trigger returns) -/
theorem cplay_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), AR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by ar_rfl
  | m :: ms, s => (cplay_ar R X ctr cpy dest tgt legal ms _).after (cmove_ar R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_ar (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : AR s (entW R X p s) := by
  refine (begT_ar _ _ _).after ?_
  show AR s (entW0 R X p s)
  unfold entW0; split
  · ar_by window_ar R.abil _ _ _
  · split <;> ar_rfl

theorem advStepX_ar (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : AR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · ar_rfl
  · ar_by entW_ar R X _ _

theorem settleC_ar (R : Rules) (c : CS) : AR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · ar_rfl
  · ar_by window_ar R.abil _ _ _

theorem landC_ar (R : Rules) (c : CS) (pl i : Nat) : AR c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · ar_rfl
  · split <;> ar_rfl

theorem fcstep_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    AR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), AR s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m => (cmove_ar R' X ctr cpy dest tg' legal _ _).after ((trigC_ar _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) ((cmove_ar R' X ctr cpy dest tg' legal _ _).after ((trigC_ar _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) (cmove_ar R' X ctr cpy dest tg' legal m s.cc))))))
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), AR cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc => (cmove_ar R' X ctr cpy dest tg' legal _ _).after ((trigC_ar _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) ((cmove_ar R' X ctr cpy dest tg' legal _ _).after ((trigC_ar _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) (cmove_ar R' X ctr cpy dest tg' legal m cc))))))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · ar_by cmove_ar R X ctr cpy dest tgt legal _ _
      · ar_rfl
    · apply AR.after _ (advStepX_ar R _ a (fsOf s))
      all_goals (try ar_by settleC_ar R _)
  · split
    · split
      · ar_rfl
      · rename_i mv tg _
        have hp : AR s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> ar_rfl
        exact (hg _ _ _ _).after hp
    · split; ar_by hcm _ _ _; ar_rfl
    · split; ar_by hcm _ _ _; ar_rfl
    · split; ar_by hcm _ _ _; ar_rfl
    · split
      · apply AR.after _ (landC_ar R s.cc.c _ _)
        all_goals (try ar_by cmove_ar R X ctr cpy dest tgt legal _ _)
      · ar_rfl
    · split; ar_by hcm _ _ _; ar_rfl
    · ar_rfl
    · ar_by cmove_ar R X ctr cpy dest tgt legal _ _
    · ar_by cmove_ar R X ctr cpy dest tgt legal _ _
    · split
      · ar_rfl
      · split
        · ar_by hcm _ _ _
        · ar_rfl
    · ar_by hcm _ _ _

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
    · ar_by fcstep_ar R X ctr cpy dest tgt legal a s _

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
      (fun cc h => (cmove_ar _ X ctr cpy dest _ legal _ _).after ((trigC_ar _ _ _).after (AR.after ((annW_ar _ _ _).after (AR.same rfl rfl)) h)))
      annFuel s.cc (by ar_rfl)

theorem lstep_ar (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    AR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · ar_rfl
  · split
    · apply (annFC_ar R ctr cpy dest tgt legal X _).after ((purgeFC_ar R _).after _)
      ar_by cmove_ar R X ctr cpy dest tgt legal _ _
    · exact (annFC_ar R ctr cpy dest tgt legal X _).after ((purgeFC_ar R _).after (gstep_ar R X ctr cpy dest tgt legal a s i))



/-! ## the announce loop: fuel, completeness, ward -/

/-- everything logged has announced its targets -/
def annDone (cc : CC) : Prop := cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann

instance (cc : CC) : Decidable (annDone cc) := inferInstanceAs (Decidable (_ ≤ _))

section loop
variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat)

theorem annLoop_succ (k : Nat) (cc : CC) : annLoop R ctr cpy dest tgt legal X ap (k + 1) cc =
    if cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann then cc
    else annLoop R ctr cpy dest tgt legal X ap k (fcAgain R ctr cpy dest tgt legal X ap cc) := rfl

theorem annLoop_done (k : Nat) (cc : CC) (h : annDone cc) : annLoop R ctr cpy dest tgt legal X ap k cc = cc := by
  cases k with
  | zero => rfl
  | succ k => rw [annLoop_succ, if_pos (show cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann from h)]

/-- THEOREM (fuel is enough): once a round logs nothing new, more fuel changes nothing -/
theorem annLoop_stable : ∀ (k : Nat) (cc : CC), annDone (annLoop R ctr cpy dest tgt legal X ap k cc) →
    ∀ j, annLoop R ctr cpy dest tgt legal X ap (k + j) cc = annLoop R ctr cpy dest tgt legal X ap k cc
  | 0, cc, h, j => by
    have h' : annDone cc := h
    rw [Nat.zero_add, annLoop_done R ctr cpy dest tgt legal X ap j cc h']; rfl
  | k + 1, cc, h, j => by
    by_cases hd : annDone cc
    · rw [annLoop_done R ctr cpy dest tgt legal X ap _ cc hd, annLoop_done R ctr cpy dest tgt legal X ap _ cc hd]
    · rw [annLoop_succ] at h ⊢
      have hd' : ¬ cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann := hd
      rw [if_neg hd'] at h ⊢
      rw [show k + 1 + j = (k + j) + 1 by omega, annLoop_succ, if_neg hd']
      exact annLoop_stable k _ h j

/-- THEOREM (the fuel cuts only endless chains): if the loop stops with something unannounced,
then after every round up to the fuel something was still unannounced: each announcement
triggered new targeted triggers, a mandatory chain as long as the fuel (104.4b) -/
theorem annLoop_cut (k : Nat) (cc : CC) (h : ¬ annDone (annLoop R ctr cpy dest tgt legal X ap k cc)) :
    ∀ j ≤ k, ¬ annDone (annLoop R ctr cpy dest tgt legal X ap j cc) := by
  intro j hj hd
  apply h
  have := annLoop_stable R ctr cpy dest tgt legal X ap j cc hd (k - j)
  rw [show j + (k - j) = k by omega] at this
  rw [this]; exact hd

/-- the loop keeps what is on the stack -/
theorem annLoop_keeps (k : Nat) (cc : CC) (y : Nat × Nat) (hy : y ∈ cc.c.ps.s.stack) (hw : isWard y = true) :
    y ∈ (annLoop R ctr cpy dest tgt legal X ap k cc).c.ps.s.stack :=
  annLoop_ind R ctr cpy dest tgt legal X ap (fun c => y ∈ c.c.ps.s.stack)
    (fun c h => fcAgain_keeps R ctr cpy dest tgt legal X ap c y h (ward_not_bad _ _ _ _ hw)) k cc hy

/-- THEOREM (603.3d + 115.10 + 702.21a, any round): a triggered ability w logged but not yet
announced (offset j), targeting a permanent o with ward k controlled by an opponent of w's
controller: the announce round puts the ward trigger naming w's OWN entry (id efresh + j) on the stack -/
theorem ward_on_announce (cc : CC) (w : Waiting (Nat × Nat)) (j : Nat) (o : GO) (k : Nat)
    (hl : (w, j) ∈ newW cc.c.ps.s) (ht : Tgt.obj o.p.id ∈ wch tgt cc.c.ps.s (cc.c.ps.s.ann + j) w)
    (ho : o ∈ cc.c.ps.s.g.objs) (hb : onBf o = true) (hc : w.ctrl ≠ o.p.ctrl)
    (hk : k ∈ wardCosts cc.c.ps.s.g o) (hok : trigOK (wtg tgt cc.c.ps.s (cc.c.ps.s.ann + j) w) legal cc.c.ps.s.g w = true) :
    (o.p.id, wardKey (ecode (w.ab.1, cc.c.ps.s.efresh + j + 1)) k) ∈ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.stack :=
  ward_on_trigger R ctr cpy dest tgt legal X ap cc w j o k hl ht ho hb hc hk hok

/-- THEOREM: the same at the end of the whole announce loop (any fuel ≥ 1), whichever round or
window logged w: ward from triggers is never late -/
theorem ward_in_annLoop (n : Nat) (cc : CC) (w : Waiting (Nat × Nat)) (j : Nat) (o : GO) (k : Nat)
    (hl : (w, j) ∈ newW cc.c.ps.s) (ht : Tgt.obj o.p.id ∈ wch tgt cc.c.ps.s (cc.c.ps.s.ann + j) w)
    (ho : o ∈ cc.c.ps.s.g.objs) (hb : onBf o = true) (hc : w.ctrl ≠ o.p.ctrl)
    (hk : k ∈ wardCosts cc.c.ps.s.g o) (hok : trigOK (wtg tgt cc.c.ps.s (cc.c.ps.s.ann + j) w) legal cc.c.ps.s.g w = true) :
    (o.p.id, wardKey (ecode (w.ab.1, cc.c.ps.s.efresh + j + 1)) k) ∈ (annLoop R ctr cpy dest tgt legal X ap (n + 1) cc).c.ps.s.stack := by
  have hnd : ¬ cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann := by
    intro h; simp only [newW, List.drop_eq_nil_of_le h] at hl; cases hl
  rw [annLoop_succ, if_neg hnd]
  exact annLoop_keeps R ctr cpy dest tgt legal X ap n _ _
    (ward_on_announce R ctr cpy dest tgt legal X ap cc w j o k hl ht ho hb hc hk hok)
    (by simp [isWard, wardKey, wardRaw]; omega)
end loop

/-- THEOREM (annW_done for the whole log): when everything logged has announced, nothing is
left to announce -/
theorem annDone_nil (tgt legal) (cc : CC) (h : annDone cc) : annEvs tgt legal cc.c.ps.s = [] := by
  simp [annEvs, newW, List.drop_eq_nil_of_le h]

/-- THEOREM (after every input and step entry): when the full game's step ends with a player
about to get priority, either every logged trigger has announced its targets, or the announce
chain ran through all the fuel, every round logging new targeted triggers (a mandatory loop) -/
theorem annFC_announced (R ctr cpy dest tgt legal X) (s : FC)
    (hd : (annFC R ctr cpy dest tgt legal X s).cc.c.ps.stepDone = false) :
    annDone (annFC R ctr cpy dest tgt legal X s).cc ∨
      ∀ j ≤ annFuel, ¬ annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active j s.cc) := by
  by_cases h0 : s.cc.c.ps.stepDone = true
  · simp [annFC, h0] at hd
  · have e : (annFC R ctr cpy dest tgt legal X s).cc =
        annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc := by
      simp [annFC, h0]
    rw [e]
    by_cases h : annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc)
    · exact .inl h
    · exact .inr (annLoop_cut _ _ _ _ _ _ _ _ _ _ h)

/-- announce chains end within the fuel (no mandatory announce loop) for these rules and choices -/
def ChainsEnd (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) : Prop :=
  ∀ s : FC, annDone (annLoop (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active annFuel s.cc)

/-- a player about to get priority sees every logged trigger announced -/
def AnnOK (s : FC) : Prop := s.cc.c.ps.stepDone = false → annDone s.cc

theorem lstep_announced (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X)
    (s : FC) (i : FIn) (h : AnnOK s) : AnnOK (lstep R ctr cpy dest tgt legal X a s i) := by
  have key : ∀ s1 : FC, AnnOK (annFC R ctr cpy dest tgt legal X s1) := by
    intro s1 hd
    by_cases h0 : s1.cc.c.ps.stepDone = true
    · simp [annFC, h0] at hd
    · have e : (annFC R ctr cpy dest tgt legal X s1).cc =
          annLoop (rulesC s1 R) ctr cpy dest (tgtC s1 tgt) legal X s1.pos.active annFuel s1.cc := by
        simp [annFC, h0]
      rw [e]; exact hE s1
  unfold lstep; split
  · exact h
  · split
    · exact key _
    · exact key _

/-- MAIN THEOREM (603.3d, whole games): with announce chains that end, after every input and
every step entry where a player is about to get priority, every triggered ability ever put on
the stack has announced its targets (nothing is left for annW); with `announced_stays` each
announces exactly once -/
theorem lrun_all_announced (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X) :
    ∀ (is : List FIn) (s : FC), AnnOK s → AnnOK (lrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => lrun_all_announced R ctr cpy dest tgt legal X a hE is _
      (lstep_announced R ctr cpy dest tgt legal X a hE s i h)

theorem lrun_annW_done (R ctr cpy dest tgt legal X a) (hE : ChainsEnd R ctr cpy dest tgt legal X)
    (is : List FIn) (s : FC) (h : AnnOK s)
    (hd : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    annEvs tgt legal (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s = [] :=
  annDone_nil tgt legal _ (lrun_all_announced R ctr cpy dest tgt legal X a hE is s h hd)

/-- MAIN THEOREM (603.3d, whole games with players leaving, any inputs, any cards): the trigger
log at the start is a prefix of the log at the end; the announcement count only goes up and stays
within the log -/
theorem lrun_ar (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), AR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by ar_rfl
  | i :: is, s => (lrun_ar R ctr cpy dest tgt legal X a is _).after (lstep_ar R X ctr cpy dest tgt legal a s i)

/-- THEOREM (603.3d, exactly once): an entry announced by some point of a game stays at the same
place in the log and stays announced whatever happens afterwards; every later announcement batch
(`annEvs` = the log after the count) lies wholly after it -/
theorem announced_stays (R ctr cpy dest tgt legal X a) (is js : List FIn) (s : FC)
    (h0 : s.cc.c.ps.s.ann ≤ s.cc.c.ps.s.plog.length) (i : Nat)
    (hi : i < (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.ann) :
    let t := lrun R ctr cpy dest tgt legal X a (is ++ js) s
    i < t.cc.c.ps.s.ann ∧
      t.cc.c.ps.s.plog[i]? = (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.plog[i]? := by
  intro t
  have e : t = lrun R ctr cpy dest tgt legal X a js (lrun R ctr cpy dest tgt legal X a is s) := by
    simp [t, lrun, List.foldl_append]
  have r1 := lrun_ar R ctr cpy dest tgt legal X a is s
  have r2 := lrun_ar R ctr cpy dest tgt legal X a js (lrun R ctr cpy dest tgt legal X a is s)
  rw [e]
  have b1 := r1.2 h0
  have b2 := r2.2 b1.2
  refine ⟨Nat.lt_of_lt_of_le hi b2.1, ?_⟩
  obtain ⟨l, hl⟩ := r2.1
  rw [← hl, List.getElem?_append_left (Nat.lt_of_lt_of_le hi b1.2)]

end CR.AnnRun
