import CR.AnnRun
import CR.TargetRule
set_option linter.deprecated false
/-!
# 601.2c/602.2b/603.3d whole games: every entry record's targets were legal when chosen

`WG.etg` holds one record (entry id, stack key, targets) per ability entry. Records are made in
exactly two places: an activation input (`preAct`, only when every chosen target passes `legalG`
in the state before the input) and the 603.3d announcement (`annW`, only kept triggers whose
chosen targets pass `legalG` in the state it announces in). Every other step copies, syncs
(`syncE`) or erases (`eraseU`) records. `ER L s t`: every record of t is one of s's or was born
legal (by `legalG L`, source = the record's object) in some state w no older than s (entry-id
counter `efresh` between s's and the record's own id, which is the counter at its birth).
* `lrun_er`: over ANY whole game (lrun: any inputs, cards, choices) ER holds start -> end
* `lrun_all_targets_ok`: from a game with no records, every record ever present was legal when made
-/
namespace CR.EtgRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TargetEvents
open CR.TargetRule CR.AnnRun

abbrev Rec := Nat × (Nat × Nat) × List Tgt

/-- r was chosen in a state w (entry counter at least e, at most r's id) with all targets legal -/
def Born (L : Game → Tgt → Bool) (e : Nat) (r : Rec) : Prop :=
  ∃ w : WG, e ≤ w.efresh ∧ w.efresh ≤ r.1 ∧ ∀ t ∈ r.2.2, legalG L w.g r.2.1.1 t = true

/-- t's records are s's or were born legal after s -/
def ER (L : Game → Tgt → Bool) (s t : WG) : Prop :=
  s.efresh ≤ t.efresh ∧ ∀ r ∈ t.etg, r ∈ s.etg ∨ Born L s.efresh r

variable {L : Game → Tgt → Bool}

theorem Born.mono {e e' : Nat} {r : Rec} (h : Born L e r) (he : e' ≤ e) : Born L e' r := by
  obtain ⟨w, h1, h2, h3⟩ := h; exact ⟨w, Nat.le_trans he h1, h2, h3⟩

theorem ER.same {s s' : WG} (h1 : s'.etg = s.etg) (h2 : s'.efresh = s.efresh) : ER L s s' :=
  ⟨h2 ▸ Nat.le_refl _, fun _ hr => .inl (h1 ▸ hr)⟩

macro "er_rfl" : tactic => `(tactic| exact ER.same rfl rfl)

theorem ER.mid {a a' b b' : WG} (h : ER L a' b') (e3 : b.etg = b'.etg) (e4 : b.efresh = b'.efresh)
    (e1 : a'.etg = a.etg) (e2 : a'.efresh = a.efresh) : ER L a b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [e4, ← e2]; exact h1, fun r hr => ?_⟩
  rw [e3] at hr; rw [← e1, ← e2]; exact h2 r hr

macro "er_by " t:term : tactic => `(tactic| (apply ER.mid ($t) <;> rfl))

theorem ER.after {a b c : WG} (h2 : ER L b c) (h1 : ER L a b) : ER L a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun r hr => ?_⟩
  rcases h2.2 r hr with h | h
  · exact h1.2 r h
  · exact .inr (h.mono h1.1)

/-! ## the two places records are born -/

/-- annW (603.3d): new records are kept triggers, legal in the state announced in -/
theorem annW_er (tgt L) (cc : CC) : ER L cc.c.ps.s (annW tgt L cc).c.ps.s := by
  refine ⟨Nat.le_add_right _ _, fun r hr => ?_⟩
  rcases annW_etg tgt L cc r hr with h | h
  · obtain ⟨w, j, _, e, _, hl⟩ := annRecs_ok tgt L _ r h
    exact .inr ⟨cc.c.ps.s, Nat.le_refl _, by rw [e]; exact Nat.le_add_right _ _, hl⟩
  · exact .inl h

/-- preAct (602.2b): the activation's record, made only when its targets passed legalG -/
theorem preAct_er (s : FC) (ts : (Nat × Nat) → List Tgt) (mv : Move)
    (h : actTgtBad L ts s.cc.c.ps.s.g mv = false) : ER L s.cc.c.ps.s (preAct s ts mv).cc.c.ps.s := by
  unfold preAct; split
  · rename_i src k _
    refine ⟨Nat.le_succ _, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with e | e
    · subst e
      simp only [actTgtBad, Bool.not_eq_false', List.all_eq_true] at h
      exact .inr ⟨s.cc.c.ps.s, Nat.le_refl _, Nat.le_refl _, h⟩
    · exact .inl (syncE_sub _ _ r e)
  · er_rfl

theorem eraseU_er (s : WG) (u : Nat) : ER L s (eraseU s u) := by
  unfold eraseU; split
  · split
    · er_rfl
    · exact ⟨Nat.le_refl _, fun r hr => .inl (List.mem_filter.mp hr).1⟩
  · er_rfl

theorem sbaFix_etg (abil) (s : WG) :
    (sbaFix (wsys abil).toSBASys s).etg = s.etg ∧ (sbaFix (wsys abil).toSBASys s).efresh = s.efresh := by
  refine sbaFix_pres _ (fun t => t.etg = s.etg ∧ t.efresh = s.efresh) ?_ s ⟨rfl, rfl⟩
  intro t ht
  show (wstepL abil t).etg = s.etg ∧ (wstepL abil t).efresh = s.efresh
  unfold wstepL; split
  · unfold wstep; split <;> exact ht
  · exact ht

/-! ## the window, resolution, priority -/

theorem wstepL_er (abil) (s : WG) : ER L s (wstepL abil s) := by
  unfold wstepL wstep; split
  · er_rfl
  · er_rfl

theorem window_er (abil) (k a : Nat) (s : WG) : ER L s (window (wsys abil) k a s) := by
  have := sbaFix_etg abil s
  exact ER.same this.1 this.2

theorem trigC_er (abil pre) (cc : CC) : ER L cc.c.ps.s (trigC abil pre cc).c.ps.s := by er_rfl

theorem begT_er (abil p) (s : WG) : ER L s (begT abil p s) := by
  unfold begT; er_rfl

theorem auraRes_er (ts ok x) (s : WG) : ER L s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> er_rfl

theorem resolveTop_er (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, ER L s (eff x s))
    (k a : Nat) (s : WG) : ER L s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · er_rfl
  · exact (window_er _ _ _ _).after ((hE _ _).after (ER.same rfl rfl))

theorem gpass_er (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, ER L s (eff x s)) (p : PS) :
    ER L p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · er_rfl
  · split
    · er_rfl
    · er_by resolveTop_er abil eff hE _ _ _

theorem leaveStack_er (s : WG) (t : Nat) (z : Zone) : ER L s (leaveStack s t z) := by er_rfl

theorem copyWG_er (s : WG) (t : Nat) (c : Option Nat) : ER L s (copyWG s t c) := by
  unfold copyWG; split <;> er_rfl

theorem effOf_er (tbl : (Nat × Nat) → EffI) (x) (s : WG) : ER L s (effOf tbl x s) := by er_rfl

theorem effC_er (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : ER L s (effC tbl x s) := by
  unfold effC; split
  · er_rfl
  · first | er_rfl | (unfold counterWG; split <;> er_rfl)

theorem effCC_er (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    ER L s (effCC tbl x s) := by
  unfold effCC; split
  · er_by effC_er _ x s
  · exact (copyWG_er _ _ _).after (effC_er _ x s)

theorem effF_er (tbl dest) (x) (s : WG) : ER L s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_er _ _ _).after (effCC_er tbl x s)
  · er_by effCC_er tbl x s

theorem effT0_er (tbl dest tgt L) (x) (s : WG) : ER L s (effT0 tbl dest tgt L x s) := by
  unfold effT0; split
  · split
    · er_rfl
    · split
      · exact leaveStack_er _ _ _
      · exact eraseU_er s _
  split
  · exact (auraRes_er _ _ _ _).after (effF_er _ dest x s)
  · split <;> er_rfl

theorem effT_er (tbl dest tgt L) (x) (s : WG) : ER L s (effT tbl dest tgt L x s) :=
  effT0_er tbl dest (tgtE s tgt) L x s

/-! ## player moves -/

theorem cast_er (cost sorc mp) (c : CS) (pl i : Nat) : ER L c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split <;> er_rfl

theorem activate_er (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : ER L c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  er_rfl

theorem activateMana_er (mab paying) (c : CS) (pl src k : Nat) :
    ER L c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  split; · er_rfl
  er_rfl

theorem move_er (R : Rules) (m : Move) (c : CS) : ER L c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => er_by cast_er _ _ _ c pl i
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
      rcases wardPay_cases R c with e | ⟨x, rest, P, _, _, _, _, _, e⟩ <;> rw [e] <;> er_rfl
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
    er_by tmoveT_er R ctr cpy dest tgt L (.attack ap _) s.c
  | draw ap => er_by window_er R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> er_rfl

/-- the combat loop keeps ER L (no delayed trigger returns) -/
theorem cplay_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L) :
    ∀ (ms : List CMove) (s : CC), ER L s.c.ps.s (cplay R ctr cpy dest tgt L X ms s).c.ps.s
  | [], _ => by er_rfl
  | m :: ms, s => (cplay_er R X ctr cpy dest tgt L ms _).after (cmove_er R X ctr cpy dest tgt L m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_er (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : ER L s (entW R X p s) := by
  refine (begT_er _ _ _).after ?_
  show ER L s (entW0 R X p s)
  unfold entW0; split
  · er_by window_er R.abil _ _ _
  · split <;> er_rfl

theorem advStepX_er (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : ER L fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · er_rfl
  · er_by entW_er R X _ _

theorem settleC_er (R : Rules) (c : CS) : ER L c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · er_rfl
  · er_by window_er R.abil _ _ _

theorem landC_er (R : Rules) (c : CS) (pl i : Nat) : ER L c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · er_rfl
  · split <;> er_rfl

theorem fcstep_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) (s : FC) (i : FIn) :
    ER L s.cc.c.ps.s (fcstep R ctr cpy dest tgt L X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), ER L s.cc.c.ps.s (fcAct R' ctr cpy dest tg' L X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m => (cmove_er R' X ctr cpy dest tg' L _ _).after ((trigC_er _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) ((cmove_er R' X ctr cpy dest tg' L _ _).after ((trigC_er _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) (cmove_er R' X ctr cpy dest tg' L m s.cc))))))
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), ER L cc.c.ps.s (fcAct R' ctr cpy dest tg' L X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc => (cmove_er R' X ctr cpy dest tg' L _ _).after ((trigC_er _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) ((cmove_er R' X ctr cpy dest tg' L _ _).after ((trigC_er _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) (cmove_er R' X ctr cpy dest tg' L m cc))))))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · er_by cmove_er R X ctr cpy dest tgt L _ _
      · er_rfl
    · apply ER.after _ (advStepX_er R _ a (fsOf s))
      all_goals (try er_by settleC_er R _)
  · split
    · split
      · er_rfl
      · rename_i mv tg hb
        have hp : ER L s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s :=
          preAct_er s _ mv (by simp only [Bool.or_eq_true, not_or] at hb; simpa using hb.2)
        exact (hg _ _ _ _).after hp
    · split; er_by hcm _ _ _; er_rfl
    · split; er_by hcm _ _ _; er_rfl
    · split; er_by hcm _ _ _; er_rfl
    · split
      · apply ER.after _ (landC_er R s.cc.c _ _)
        all_goals (try er_by cmove_er R X ctr cpy dest tgt L _ _)
      · er_rfl
    · split; er_by hcm _ _ _; er_rfl
    · er_rfl
    · er_by cmove_er R X ctr cpy dest tgt L _ _
    · er_by cmove_er R X ctr cpy dest tgt L _ _
    · split
      · er_rfl
      · split
        · er_by hcm _ _ _
        · er_rfl
    · er_by hcm _ _ _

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
    · er_by fcstep_er R X ctr cpy dest tgt L a s _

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
      (fun cc h => (cmove_er _ X ctr cpy dest _ L _ _).after ((trigC_er _ _ _).after (ER.after ((annW_er _ _ _).after (ER.same rfl rfl)) h)))
      annFuel s.cc (by er_rfl)

theorem lstep_er (R : Rules) (X : RCtx) (ctr cpy dest tgt L a) (s : FC) (i : FIn) :
    ER L s.cc.c.ps.s (lstep R ctr cpy dest tgt L X a s i).cc.c.ps.s := by
  unfold lstep; split
  · er_rfl
  · split
    · apply (annFC_er R ctr cpy dest tgt L X _).after ((purgeFC_er R _).after _)
      er_by cmove_er R X ctr cpy dest tgt L _ _
    · exact (annFC_er R ctr cpy dest tgt L X _).after ((purgeFC_er R _).after (gstep_er R X ctr cpy dest tgt L a s i))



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
