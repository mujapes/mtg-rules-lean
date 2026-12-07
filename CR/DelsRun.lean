import CR.PTFixed
import CR.DelayExpire
set_option linter.deprecated false
/-!
# GAPS 303: a delayed trigger, once gone, never comes back (whole games)

Delayed triggers live in the window state (WG.dels), each with a uid from the counter WG.dfresh
when it joins (trigC, 603.7a). Only trigC and begT change WG.dels (removing expired or fired
ones, adding new ones with fresh uids); every other step of the loop copies the window state.
So over any whole game (lrun: any inputs, cards, choices) the relation DR holds between the
start and the end: the counter never goes down and every delayed trigger at the end either was
there at the start or is new (uid at least the start counter). Hence a delayed trigger that has
left WG.dels never returns, and (DelayExpire) only triggers in WG.dels can fire.
-/
namespace CR.DelsRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- s' only holds delayed triggers that s held, or new ones (uid ≥ s's counter) -/
def DR (s s' : WG) : Prop :=
  s.dfresh ≤ s'.dfresh ∧ ∀ d ∈ s'.dels, d.uid ∈ s.dels.map (·.uid) ∨ s.dfresh ≤ d.uid

theorem DR.same {s s' : WG} (h1 : s'.dels = s.dels) (h2 : s'.dfresh = s.dfresh) : DR s s' := by
  refine ⟨Nat.le_of_eq h2.symm, fun d hd => .inl ?_⟩
  rw [h1] at hd; exact List.mem_map.mpr ⟨d, hd, rfl⟩

macro "dr_rfl" : tactic => `(tactic| exact DR.same rfl rfl)

/-- move a DR fact across states with the same delayed-trigger fields (definitionally) -/
theorem DR.mid {a a' b b' : WG} (h : DR a' b') (e3 : b.dels = b'.dels) (e4 : b.dfresh = b'.dfresh)
    (e1 : a'.dels = a.dels) (e2 : a'.dfresh = a.dfresh) : DR a b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [← e2, e4]; exact h1, fun d hd => ?_⟩
  rw [e3] at hd; rw [← e1, ← e2]; exact h2 d hd

macro "dr_by " t:term : tactic => `(tactic| (apply DR.mid ($t) <;> rfl))

theorem DR.after {a b c : WG} (h2 : DR b c) (h1 : DR a b) : DR a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun d hd => ?_⟩
  rcases h2.2 d hd with h | h
  · obtain ⟨e, he, hu⟩ := List.mem_map.mp h
    rcases h1.2 e he with h' | h'
    · exact .inl (hu ▸ h')
    · exact .inr (hu ▸ h')
  · exact .inr (Nat.le_trans h1.1 h)

/-! ## the window, resolution, priority -/

theorem wstepL_dr (abil) (s : WG) : DR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · dr_rfl
  · dr_rfl

theorem window_dr (abil) (k a : Nat) (s : WG) : DR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => DR s t)
    (fun t ht => (wstepL_dr abil t).after ht) s (by dr_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_dr (abil pre) (cc : CC) : DR cc.c.ps.s (trigC abil pre cc).c.ps.s := by
  refine ⟨Nat.le_add_right _ _, fun d hd => ?_⟩
  simp only [trigC, List.mem_filter, List.mem_append] at hd
  rcases hd.1 with h | h
  · exact .inl (List.mem_map.mpr ⟨d, h, rfl⟩)
  · exact .inr (numb_ge _ _ d h)

theorem begT_dr (abil p) (s : WG) : DR s (begT abil p s) := by
  refine ⟨Nat.le_refl _, fun d hd => .inl ?_⟩
  simp only [begT, List.mem_filter] at hd
  exact List.mem_map.mpr ⟨d, hd.1.1, rfl⟩

theorem auraRes_dr (ts ok x) (s : WG) : DR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> dr_rfl

theorem resolveTop_dr (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, DR s (eff x s))
    (k a : Nat) (s : WG) : DR s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · dr_rfl
  · exact (window_dr _ _ _ _).after ((hE _ _).after (DR.same rfl rfl))

theorem gpass_dr (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, DR s (eff x s)) (p : PS) :
    DR p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · dr_rfl
  · split
    · dr_rfl
    · dr_by resolveTop_dr abil eff hE _ _ _

theorem leaveStack_dr (s : WG) (t : Nat) (z : Zone) : DR s (leaveStack s t z) := by dr_rfl

theorem copyWG_dr (s : WG) (t : Nat) (c : Option Nat) : DR s (copyWG s t c) := by
  unfold copyWG; split <;> dr_rfl

theorem effOf_dr (tbl : (Nat × Nat) → EffI) (x) (s : WG) : DR s (effOf tbl x s) := by dr_rfl

theorem effC_dr (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : DR s (effC tbl x s) := by
  unfold effC; split
  · dr_rfl
  · first | dr_rfl | (unfold counterWG; split <;> dr_rfl)

theorem effCC_dr (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    DR s (effCC tbl x s) := by
  unfold effCC; split
  · dr_by effC_dr _ x s
  · exact (copyWG_dr _ _ _).after (effC_dr _ x s)

theorem effF_dr (tbl dest) (x) (s : WG) : DR s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_dr _ _ _).after (effCC_dr tbl x s)
  · dr_by effCC_dr tbl x s

theorem effT0_dr (tbl dest tgt legal) (x) (s : WG) : DR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · dr_rfl
    · split
      · exact leaveStack_dr _ _ _
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; dr_rfl
  split
  · exact (auraRes_dr _ _ _ _).after (effF_dr _ dest x s)
  · split <;> dr_rfl

theorem effT_dr (tbl dest tgt legal) (x) (s : WG) : DR s (effT tbl dest tgt legal x s) :=
  effT0_dr tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_dr (cost sorc mp) (c : CS) (pl i : Nat) : DR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split <;> dr_rfl

theorem activate_dr (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : DR c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  dr_rfl

theorem activateMana_dr (mab paying) (c : CS) (pl src k : Nat) :
    DR c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  split; · dr_rfl
  dr_rfl

theorem move_dr (R : Rules) (m : Move) (c : CS) : DR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => dr_by cast_dr _ _ _ c pl i
  | act pl src k cs => dr_by activate_dr _ _ c pl src k cs
  | mana pl src k paying => dr_by activateMana_dr _ _ c pl src k
  | pass => dr_by gpass_dr _ _ _ (fun x s => effOf_dr R.eff x s) c.ps

theorem tmove_dr (R : Rules) (m : TMove) (c : CS) : DR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => dr_by move_dr R m c
  | check k active => dr_by window_dr R.abil k active _
  | _ => dr_rfl

theorem tmoveT_dr (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    DR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : DR c.ps.s (wardPay R c).ps.s := by
      rcases wardPay_cases R c with e | ⟨x, rest, P, _, _, _, _, _, e⟩ <;> rw [e] <;> dr_rfl
    exact (gpass_dr _ _ _ (fun x s => effT_dr _ dest tgt legal x s) (wardPay R c).ps).after hw
  · dr_by tmove_dr R _ c

theorem tplayT_dr (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), DR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by dr_rfl
  | m :: ms, c => (tplayT_dr R ctr cpy dest tgt legal ms _).after (tmoveT_dr R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    DR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show DR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_dr R ctr cpy dest tgt legal m s.c
    cases m <;> dr_by this
  | block dp B => dr_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> dr_rfl
  | band _ _ => dr_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    dr_by tmoveT_dr R ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap => dr_by window_dr R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> dr_rfl

/-- the combat loop keeps DR (no delayed trigger returns) -/
theorem cplay_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), DR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by dr_rfl
  | m :: ms, s => (cplay_dr R X ctr cpy dest tgt legal ms _).after (cmove_dr R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_dr (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : DR s (entW R X p s) := by
  refine (begT_dr _ _ _).after ?_
  show DR s (entW0 R X p s)
  unfold entW0; split
  · dr_by window_dr R.abil _ _ _
  · split <;> dr_rfl

theorem advStepX_dr (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : DR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · dr_rfl
  · dr_by entW_dr R X _ _

theorem settleC_dr (R : Rules) (c : CS) : DR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · dr_rfl
  · dr_by window_dr R.abil _ _ _

theorem landC_dr (R : Rules) (c : CS) (pl i : Nat) : DR c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · dr_rfl
  · split <;> dr_rfl

theorem fcstep_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    DR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), DR s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m => (cmove_dr R' X ctr cpy dest tg' legal _ _).after ((trigC_dr _ _ _).after (DR.after (DR.same rfl rfl) ((cmove_dr R' X ctr cpy dest tg' legal _ _).after ((trigC_dr _ _ _).after (DR.after (DR.same rfl rfl) (cmove_dr R' X ctr cpy dest tg' legal m s.cc))))))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · dr_by cmove_dr R X ctr cpy dest tgt legal _ _
      · dr_rfl
    · apply DR.after _ (advStepX_dr R _ a (fsOf s))
      all_goals (try dr_by settleC_dr R _)
  · split
    · split
      · dr_rfl
      · rename_i mv tg _
        have hp : DR s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> dr_rfl
        have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), DR cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
          fun R' tg' m cc => (cmove_dr R' X ctr cpy dest tg' legal _ _).after ((trigC_dr _ _ _).after (DR.after (DR.same rfl rfl) ((cmove_dr R' X ctr cpy dest tg' legal _ _).after ((trigC_dr _ _ _).after (DR.after (DR.same rfl rfl) (cmove_dr R' X ctr cpy dest tg' legal m cc))))))
        exact (hg _ _ _ _).after hp
    · split; dr_by hcm _ _ _; dr_rfl
    · split; dr_by hcm _ _ _; dr_rfl
    · split; dr_by hcm _ _ _; dr_rfl
    · split
      · apply DR.after _ (landC_dr R s.cc.c _ _)
        all_goals (try dr_by cmove_dr R X ctr cpy dest tgt legal _ _)
      · dr_rfl
    · split; dr_by hcm _ _ _; dr_rfl
    · dr_rfl
    · dr_by cmove_dr R X ctr cpy dest tgt legal _ _
    · dr_by cmove_dr R X ctr cpy dest tgt legal _ _
    · split
      · dr_rfl
      · split
        · dr_by hcm _ _ _
        · dr_rfl
    · dr_by hcm _ _ _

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
    · dr_by fcstep_dr R X ctr cpy dest tgt legal a s _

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
      (fun cc h => (cmove_dr _ X ctr cpy dest _ legal _ _).after ((trigC_dr _ _ _).after (DR.after (DR.same rfl rfl) h)))
      annFuel s.cc (by dr_rfl)

theorem lstep_dr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    DR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · dr_rfl
  · split
    · apply (annFC_dr R ctr cpy dest tgt legal X _).after ((purgeFC_dr R _).after _)
      dr_by cmove_dr R X ctr cpy dest tgt legal _ _
    · exact (annFC_dr R ctr cpy dest tgt legal X _).after ((purgeFC_dr R _).after (gstep_dr R X ctr cpy dest tgt legal a s i))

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
    (abil pre) (cc : CC) (hcc : cc.c.ps.s = (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s)
    (w : Waiting (Nat × Nat)) (hw : w ∈ (trigC abil pre cc).c.ps.s.pend) (hn : w ∉ cc.c.ps.s.pend)
    (hc : w ∉ collect abil pre cc.c.ps.s.g (cc.c.ps.s.g.evs.drop pre.evs.length)) :
    ∃ d, d.uid ≠ u ∧ w ∈ dfire d (devs cc.c.ps.s.g pre.evs.length d) := by
  obtain ⟨d, hd, hf⟩ := CR.DelayExpire.trigC_fires_only_alive abil pre cc w hw hn hc
  refine ⟨d, ?_, hf⟩
  rcases hd with ⟨hd, _⟩ | ⟨hd, _⟩
  · rw [hcc] at hd; exact gone_never_returns R ctr cpy dest tgt legal X a is s u hu hg d hd
  · have h1 := CR.DelayExpire.numb_ge_any _ _ d hd
    have h2 := dfresh_mono R ctr cpy dest tgt legal X a is s
    rw [hcc] at h1; omega

end CR.DelsRun
