import CR.OutsideRun
import CR.Assimilate
set_option linter.deprecated false
/-!
# GAPS 135 whole-run: lasting control effects (613.1b layer 2) survive every step of the loop

OR s s' (here: lasting control records persist): every control effect of s that is not "until
end of turn" is still in s'.g.ctleffs. Effects only append (EffI.control) and book effects keep
the list (BookOnly); cleanup (514.2) removes only eot ones. Same layout as OutsideRun.
Main: `lrun_ctl`, `assim_stays`.
-/
namespace CR.CtlRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

theorem prim_ctl (src : Nat) (g : Game) (p : Prim) : (prim src g p).ctleffs = g.ctleffs := by
  cases p <;> simp only [prim] <;> (try split) <;> first | rfl | simp

theorem runPrims_ctl (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).ctleffs = g.ctleffs
  | [], _ => rfl
  | p :: ps, g => by
      show (runPrims src (prim src g p) ps).ctleffs = _
      rw [runPrims_ctl src ps, prim_ctl]

theorem moveBf_ctl (g : Game) (t : Nat) (z : Zone) : (moveBf g t z).ctleffs = g.ctleffs := by
  unfold moveBf; split <;> rfl

theorem moveFirst_ctl (q : GO → Bool) (z : Zone) (g : Game) : (moveFirst q z g).ctleffs = g.ctleffs := by
  unfold moveFirst; split <;> rfl

theorem setTap_ctl (g : Game) (t : Nat) (on : Bool) : (setTap g t on).ctleffs = g.ctleffs := by
  unfold setTap; split
  · rfl
  · split <;> rfl

theorem attachG_ctl (g : Game) (a t : Nat) : (attachG g a t).ctleffs = g.ctleffs := by
  rcases attachG_cases g a t with e | e <;> rw [e] <;> rfl

theorem attachPG_ctl (g : Game) (a q : Nat) : (attachPG g a q).ctleffs = g.ctleffs := by
  rcases attachPG_cases g a q with e | e <;> rw [e] <;> rfl

theorem putOnto_ctl (g : Game) (t h : Nat) : (putOnto g t h).ctleffs = g.ctleffs := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  all_goals first | rfl | exact moveFirst_ctl _ _ _ | (rw [attachG_ctl]; exact moveFirst_ctl _ _ _)

theorem bringOut_ctl (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : (bringOut g pl q z).ctleffs = g.ctleffs := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]

/-- 613.1b: an effect never removes a control record; only EffI.control adds one -/
theorem run_ctl_sub : ∀ (e : EffI) (g : Game), ∀ x ∈ g.ctleffs, x ∈ (e.run g).ctleffs
  | .prims src ps, g, x, h => by show x ∈ (runPrims src g ps).ctleffs; rw [runPrims_ctl]; exact h
  | .leave t z, g, x, h => by simp only [EffI.run]; split; exact h; rw [moveBf_ctl]; exact h
  | .token p, g, x, h => h
  | .first q z, g, x, h => by simp only [EffI.run]; split; exact h; rw [moveFirst_ctl]; exact h
  | .move t z, g, x, h => by simp only [EffI.run]; split; exact h; rw [moveFirst_ctl]; exact h
  | .tap t on, g, x, h => by show x ∈ (setTap g t on).ctleffs; rw [setTap_ctl]; exact h
  | .control t pl, g, x, h => List.mem_append_left _ h
  | .animate t, g, x, h => h
  | .typeC _ _ _ _ _ _ _ _, g, x, h => h
  | .fromOut pl q z, g, x, h => by show x ∈ (bringOut g pl q z).ctleffs; rw [bringOut_ctl]; exact h
  | .joinAtk _ _ _, g, x, h => h
  | .desig t d on, g, x, h => h
  | .book f hf, g, x, h => by show x ∈ (f g).ctleffs; rw [(hf g).2.2.2.2]; exact h
  | .delay _ _ _ _ _, g, x, h => h
  | .attach a t, g, x, h => by show x ∈ (attachG g a t).ctleffs; rw [attachG_ctl]; exact h
  | .attachP a q, g, x, h => by show x ∈ (attachPG g a q).ctleffs; rw [attachPG_ctl]; exact h
  | .putOnto t h', g, x, h => by show x ∈ (putOnto g t h').ctleffs; rw [putOnto_ctl]; exact h
  | .putOntoC t, g, x, h => by show x ∈ (putOnto g t _).ctleffs; rw [putOnto_ctl]; exact h
  | .under e pl, g, x, h => by show x ∈ (onObj (e.run g) g.fresh _).ctleffs; exact run_ctl_sub e g x h
  | .bind e k, g, x, h => run_ctl_sub (k g.fresh) (e.run g) x (run_ctl_sub e g x h)
  | .seq a b, g, x, h => run_ctl_sub b (a.run g) x (run_ctl_sub a g x h)
  | .bottom _ _, g, x, h => h
  | .choose pl k imp d n f o, g, x, h => run_ctl_sub (o (pickC g pl k imp d n f)) g x h

/-- the effect contains a control-changing instruction -/
def HasCtl : EffI → Prop
  | .control _ _ => True
  | .under e _ => HasCtl e
  | .bind e k => HasCtl e ∨ ∃ n, HasCtl (k n)
  | .seq a b => HasCtl a ∨ HasCtl b
  | .choose _ _ _ _ _ _ o => ∃ i, HasCtl (o i)
  | _ => False

theorem run_ctl_eq : ∀ (e : EffI) (g : Game), ¬ HasCtl e → (e.run g).ctleffs = g.ctleffs
  | .prims src ps, g, _ => runPrims_ctl src ps g
  | .leave t z, g, _ => by simp only [EffI.run]; split; rfl; exact moveBf_ctl _ _ _
  | .token p, g, _ => rfl
  | .first q z, g, _ => by simp only [EffI.run]; split; rfl; exact moveFirst_ctl _ _ _
  | .move t z, g, _ => by simp only [EffI.run]; split; rfl; exact moveFirst_ctl _ _ _
  | .tap t on, g, _ => setTap_ctl g t on
  | .control t pl, g, h => absurd trivial h
  | .animate t, g, _ => rfl
  | .typeC _ _ _ _ _ _ _ _, g, _ => rfl
  | .fromOut pl q z, g, _ => bringOut_ctl g pl q z
  | .joinAtk _ _ _, g, _ => rfl
  | .desig t d on, g, _ => rfl
  | .book f hf, g, _ => (hf g).2.2.2.2
  | .delay _ _ _ _ _, g, _ => rfl
  | .attach a t, g, _ => attachG_ctl g a t
  | .attachP a q, g, _ => attachPG_ctl g a q
  | .putOnto t h, g, _ => putOnto_ctl g t h
  | .putOntoC t, g, _ => putOnto_ctl g t _
  | .under e pl, g, h => run_ctl_eq e g h
  | .bind e k, g, h => by
      show ((k g.fresh).run (e.run g)).ctleffs = _
      rw [run_ctl_eq (k g.fresh) _ (fun h' => h (.inr ⟨_, h'⟩)), run_ctl_eq e g (fun h' => h (.inl h'))]
  | .seq a b, g, h => by
      show (b.run (a.run g)).ctleffs = _
      rw [run_ctl_eq b _ (fun h' => h (.inr h')), run_ctl_eq a g (fun h' => h (.inl h'))]
  | .bottom _ _, g, _ => rfl
  | .choose pl k imp d n f o, g, h => run_ctl_eq (o (pickC g pl k imp d n f)) g (fun h' => h ⟨_, h'⟩)

/-- every lasting (not until-end-of-turn) control effect of s is still in s' -/
def OR (s s' : WG) : Prop := ∀ e ∈ s.g.ctleffs, e.2.2.isEot = false → e ∈ s'.g.ctleffs

theorem OR.same {s s' : WG} (h : s'.g.ctleffs = s.g.ctleffs) : OR s s' := by
  intro e he _; rw [h]; exact he

theorem OR.after {a b c : WG} (h2 : OR b c) (h1 : OR a b) : OR a c :=
  fun e he hl => h2 e (h1 e he hl) hl

theorem OR.mid {a a' b b' : WG} (h : OR a' b') (e3 : b.g.ctleffs = b'.g.ctleffs)
    (e1 : a'.g.ctleffs = a.g.ctleffs) : OR a b := by
  intro e he hl; rw [e3]; exact h e (by rw [e1]; exact he) hl

theorem OR.mid2 {a a' b b' : WG} (h : OR a' b') (e3 : b.g.ctleffs = b'.g.ctleffs) (h1 : OR a a') : OR a b := by
  intro e he hl; rw [e3]; exact h e (h1 e he hl) hl

theorem OR.sub {s s' : WG} (h : ∀ e ∈ s.g.ctleffs, e ∈ s'.g.ctleffs) : OR s s' := fun e he _ => h e he

theorem tapAll_ctl : ∀ (g : Game) (l : List Nat), (tapAll g l).ctleffs = g.ctleffs
  | _, [] => rfl
  | g, i :: is => by show (tapAll (setTap g i true) is).ctleffs = _; rw [tapAll_ctl, setTap_ctl]

theorem step_ctl (g : Game) : (Gm.step g).ctleffs = g.ctleffs := by unfold Gm.step; split <;> rfl

theorem drawC_ctl (X : RCtx) (ap : Nat) (g : Game) : ∀ x ∈ g.ctleffs, x ∈ (drawC X ap g).ctleffs := by
  intro x hx; unfold drawC; split
  · exact run_ctl_sub _ g x hx
  · unfold drawG; split <;> exact hx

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

theorem primR_ctl (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).ctleffs = g.ctleffs := by
  unfold primR; split
  · rfl
  · exact prim_ctl _ _ _

theorem damageStepR_ctl (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).ctleffs = g.ctleffs :=
  foldl_ctl _ (fun h a => primR_ctl _ _ _ h _) _ g

theorem cleanupG_keeps (g : Game) : ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (cleanupG g).ctleffs :=
  fun e he hl => List.mem_filter.2 ⟨he, by simp [hl]⟩

theorem discG_ctl (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : ∀ e ∈ g.ctleffs, e.2.2.isEot = false → e ∈ (discG R pl ids g).ctleffs := by
  have h1 : (discardTo R pl ids g).ctleffs = g.ctleffs :=
    foldl_ctl _ (fun h i => by split; exact run_ctl_eq (disc1 pl i) h (fun x => x); rfl) ids g
  intro e he hl
  unfold discG; dsimp only; split
  · rw [h1]; exact he
  · exact cleanupG_keeps _ e (by rw [h1]; exact he) hl

theorem dropC_ctl (c : CS) : (dropC c).ps.s.g.ctleffs = c.ps.s.g.ctleffs := by
  show (c.ps.s.g.fcast.foldl dropOne c.ps.s.g).ctleffs = _
  exact foldl_ctl _ (fun g f => by unfold dropOne; split; rfl; split; rfl; split; rfl; rfl) _ _

syntax "gctl" : tactic
macro_rules | `(tactic| gctl) => `(tactic| first | rfl | (split <;> gctl) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack,
    moveStackObj, counterWG, attachT, attachG_ctl, attachPG_ctl, runPrims_ctl, moveFirst_ctl, moveBf_ctl, setTap_ctl,
    putOnto_ctl, step_ctl, tapAll_ctl, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_ctl] <;> gctl))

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
theorem trigC_or (abil pre) (cc : CC) : OR cc.c.ps.s (trigC abil pre cc).c.ps.s := by ck_rfl

theorem begT_or (abil p) (s : WG) : OR s (begT abil p s) := by ck_rfl

theorem auraRes_or (ts ok x) (s : WG) : OR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> ck_rfl

theorem resolveTop_or (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s))
    (k a : Nat) (s : WG) : OR s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · ck_rfl
  · exact (window_or _ _ _ _).after ((hE _ _).after (OR.same rfl))

theorem gpass_or (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s)) (p : PS) :
    OR p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · ck_rfl
  · split
    · ck_rfl
    · ck_by resolveTop_or abil eff hE _ _ _

theorem leaveStack_or (s : WG) (t : Nat) (z : Zone) : OR s (leaveStack s t z) := by ck_rfl

theorem copyWG_or (s : WG) (t : Nat) (c : Option Nat) : OR s (copyWG s t c) := by
  unfold copyWG; split <;> ck_rfl

theorem effOf_or (tbl : (Nat × Nat) → EffI) (x) (s : WG) : OR s (effOf tbl x s) := OR.sub (run_ctl_sub (tbl x) s.g)

theorem effC_or (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : OR s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_or _ x s
  · refine OR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_or _ x s); ck_rfl

theorem effCC_or (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    OR s (effCC tbl x s) := by
  unfold effCC; split
  · ck_by effC_or _ x s
  · exact (copyWG_or _ _ _).after (effC_or _ x s)

theorem effF_or (tbl dest) (x) (s : WG) : OR s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_or _ _ _).after (effCC_or tbl x s)
  · ck_by effCC_or tbl x s

theorem effT0_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · ck_rfl
    · split
      · exact leaveStack_or _ _ _
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; ck_rfl
  split
  · exact (auraRes_or _ _ _ _).after (effF_or _ dest x s)
  · split <;> ck_rfl

theorem effT_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT tbl dest tgt legal x s) :=
  effT0_or tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_or (cost sorc mp) (c : CS) (pl i : Nat) : OR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split <;> ck_rfl

theorem activate_or (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : OR c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  ck_rfl

theorem activateMana_or (mab paying) (c : CS) (pl src k : Nat) :
    OR c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  split; · ck_rfl
  ck_rfl

theorem move_or (R : Rules) (m : Move) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => ck_by cast_or _ _ _ c pl i
  | act pl src k cs => ck_by activate_or _ _ c pl src k cs
  | mana pl src k paying => ck_by activateMana_or _ _ c pl src k
  | pass => ck_by gpass_or _ _ _ (fun x s => effOf_or R.eff x s) c.ps

theorem tmove_or (R : Rules) (m : TMove) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => ck_by move_or R m c
  | check k active => ck_by window_or R.abil k active _
  | _ => ck_rfl

theorem wardPay_ctl (R : Rules) (c : CS) : (wardPay R c).ps.s.g.ctleffs = c.ps.s.g.ctleffs := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.ctleffs = c.ps.s.g.ctleffs
    exact hc.pres (fun g => g.ctleffs = c.ps.s.g.ctleffs) (fun e g he hg => by
      rw [run_ctl_eq e g (by rcases he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id)]; exact hg) rfl

theorem tmoveT_or (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    OR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : OR c.ps.s (wardPay R c).ps.s := OR.same (wardPay_ctl R c)
    exact (gpass_or _ _ _ (fun x s => effT_or _ dest tgt legal x s) (wardPay R c).ps).after hw
  · ck_by tmove_or R _ c

theorem tplayT_or (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), OR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by ck_rfl
  | m :: ms, c => (tplayT_or R ctr cpy dest tgt legal ms _).after (tmoveT_or R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    OR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show OR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_or R ctr cpy dest tgt legal m s.c
    cases m <;> ck_by this
  | block dp B => ck_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> ck_rfl
  | band _ _ => ck_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    ck_by tmoveT_or R ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap =>
    show OR s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_or _ _ _ _).after (OR.sub (drawC_ctl X ap s.c.ps.s.g))
  | fight dp asg => simp only [CMove.apply0]; split <;> ck_rfl

/-- the combat loop keeps OR (no delayed trigger returns) -/
theorem cplay_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), OR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by ck_rfl
  | m :: ms, s => (cplay_or R X ctr cpy dest tgt legal ms _).after (cmove_or R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_or (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : OR s (entW R X p s) := by
  refine (begT_or _ _ _).after ?_
  show OR s (entW0 R X p s)
  unfold entW0; split
  · exact (window_or _ _ _ _).after (OR.sub (drawC_ctl X p.active s.g))
  · split
    · ck_rfl
    · exact enter_ctl p s.g

theorem advStepX_or (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : OR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · ck_rfl
  · ck_by entW_or R X _ _

theorem settleC_or (R : Rules) (c : CS) : OR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · ck_rfl
  · ck_by window_or R.abil _ _ _

theorem landC_or (R : Rules) (c : CS) (pl i : Nat) : OR c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · ck_rfl
  · split <;> ck_rfl

theorem fcstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), OR s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m => (cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) ((cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) (cmove_or R' X ctr cpy dest tg' legal m s.cc))))))
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), OR cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc => (cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) ((cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) (cmove_or R' X ctr cpy dest tg' legal m cc))))))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · apply OR.mid2 (cmove_or R X ctr cpy dest tgt legal _ _) rfl
        exact discG_ctl R _ _ _
      · ck_rfl
    · apply OR.after _ (advStepX_or R _ a (fsOf s))
      all_goals (try ck_by settleC_or R _)
  · split
    · split
      · ck_rfl
      · rename_i mv tg _
        have hp : OR s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> ck_rfl
        exact (hg _ _ _ _).after hp
    · split; ck_by hcm _ _ _; ck_rfl
    · split; ck_by hcm _ _ _; ck_rfl
    · split; ck_by hcm _ _ _; ck_rfl
    · split
      · apply OR.after _ (landC_or R s.cc.c _ _)
        all_goals (try ck_by cmove_or R X ctr cpy dest tgt legal _ _)
      · ck_rfl
    · split; ck_by hcm _ _ _; ck_rfl
    · ck_rfl
    · ck_by cmove_or R X ctr cpy dest tgt legal _ _
    · ck_by cmove_or R X ctr cpy dest tgt legal _ _
    · split
      · ck_rfl
      · split
        · ck_by hcm _ _ _
        · ck_rfl
    · ck_by hcm _ _ _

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
    · ck_by fcstep_or R X ctr cpy dest tgt legal a s _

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
      (fun cc h => (cmove_or _ X ctr cpy dest _ legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) h)))
      annFuel s.cc (by ck_rfl)

theorem lstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · ck_rfl
  · split
    · apply (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after _)
      exact OR.mid (cmove_or R X ctr cpy dest tgt legal _ _) rfl (dropC_ctl _)
    · exact (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (gstep_or R X ctr cpy dest tgt legal a s i))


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
    (he : e ∈ s.cc.c.ps.s.g.ctleffs) (hl : e.2.2.isEot = false) :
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
      ctlIn g pl = true → ctlLive g o = pl :=
  ⟨lrun_ctl R ctr cpy dest tgt legal X a is s _ he rfl,
   fun pre post hc hp hi => Assimilate.ctlL_last _ o pre post pl .game hc rfl hp hi⟩

/-- the same from the assimilate effect itself: right after `assim` resolves in a state of the
loop, every later state keeps pl's control record for t -/
theorem assim_run_stays (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (typeOf : Nat → Option Nat) (borg src t pl : Nat) (g0 : Game)
    (hs : s.cc.c.ps.s.g = (Assimilate.assim typeOf borg src t pl).run g0) :
    (t, pl, DDur.game) ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.ctleffs :=
  lrun_ctl R ctr cpy dest tgt legal X a is s _
    (by rw [hs, (Assimilate.assim_records typeOf borg src t pl g0).1]; simp) rfl

end CR.CtlRun
