import CR.LayerWindow
set_option linter.deprecated false
/-!
# The game's P/T rule (613 layers) never changes over a whole game

`WG.pt` is the rule the 117.5 window uses to recompute power and toughness. Every step of the
main loop (window, resolution, casting, abilities, combat, draws, turn flow, 800.4a leaving)
only updates the window state with `{ s with ... }`, so the rule chosen at the start of the game
(`ptNone`, or `PTLayered.wgL`'s staged rule) is the one used in every reachable state.
No hypothesis on cards, effects, targets or inputs.
-/
namespace CR.PTFixed
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-! ## the window, resolution, priority -/

theorem window_pt (abil) (k a : Nat) (s : WG) : (window (wsys abil) k a s).pt = s.pt :=
  CR.LayerWindow.Main.window_pt abil k a s

theorem resolveTop_pt (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, (eff x s).pt = s.pt)
    (k a : Nat) (s : WG) : (resolveTop abil eff k a s).pt = s.pt := by
  unfold resolveTop; split
  · rfl
  · rw [window_pt, hE]

theorem gpass_pt (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, (eff x s).pt = s.pt) (p : PS) :
    (gpass t abil eff p).s.pt = p.s.pt := by
  unfold gpass; split
  · rfl
  · split
    · rfl
    · exact resolveTop_pt abil eff hE _ _ _

theorem leaveStack_pt (s : WG) (t : Nat) (z : Zone) : (leaveStack s t z).pt = s.pt := rfl

theorem copyWG_pt (s : WG) (t : Nat) (c : Option Nat) : (copyWG s t c).pt = s.pt := by
  unfold copyWG; split <;> rfl

theorem effOf_pt (tbl : (Nat × Nat) → EffI) (x) (s : WG) : (effOf tbl x s).pt = s.pt := rfl

theorem effC_pt (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : (effC tbl x s).pt = s.pt := by
  unfold effC; split
  · rfl
  · exact leaveStack_pt _ _ _

theorem effCC_pt (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    (effCC tbl x s).pt = s.pt := by
  unfold effCC; split
  · exact effC_pt _ x s
  · rw [copyWG_pt]; exact effC_pt _ x s

theorem effF_pt (tbl dest) (x) (s : WG) : (effF tbl dest x s).pt = s.pt := by
  unfold effF; split
  · rw [leaveStack_pt]; exact effCC_pt tbl x s
  · exact effCC_pt tbl x s

theorem effT0_pt (tbl dest tgt legal) (x) (s : WG) : (effT0 tbl dest tgt legal x s).pt = s.pt := by
  unfold effT0; split
  · split
    · rfl
    · split
      · rfl
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]
  split
  · rw [auraRes_pt]; exact effF_pt _ dest x s
  · split <;> rfl

theorem effT_pt (tbl dest tgt legal) (x) (s : WG) : (effT tbl dest tgt legal x s).pt = s.pt :=
  effT0_pt tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_pt (cost sorc mp) (c : CS) (pl i : Nat) : (Gm.cast cost sorc mp c pl i).ps.s.pt = c.ps.s.pt := by
  unfold Gm.cast
  split; · rfl
  split; · rfl
  split; · rfl
  split <;> rfl

theorem activate_pt (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : (activate abil m c pl src k cs).ps.s.pt = c.ps.s.pt := by
  unfold activate
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rfl

theorem activateMana_pt (mab paying) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.pt = c.ps.s.pt := by
  unfold activateMana
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rfl

theorem move_pt (R : Rules) (m : Move) (c : CS) : (m.apply R c).ps.s.pt = c.ps.s.pt := by
  cases m with
  | cast pl i => exact cast_pt _ _ _ c pl i
  | act pl src k cs => exact activate_pt _ _ c pl src k cs
  | mana pl src k paying => exact activateMana_pt _ _ c pl src k
  | pass => exact gpass_pt _ _ _ (fun x s => effOf_pt R.eff x s) c.ps

theorem tmove_pt (R : Rules) (m : TMove) (c : CS) : (m.apply R c).ps.s.pt = c.ps.s.pt := by
  cases m with
  | base m => exact move_pt R m c
  | check k active => exact window_pt R.abil k active _
  | _ => rfl

theorem tmoveT_pt (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    (m.applyT R ctr cpy dest tgt legal c).ps.s.pt = c.ps.s.pt := by
  unfold TMove.applyT; split
  · show (gpass _ _ _ (wardPay R c).ps).s.pt = c.ps.s.pt
    rw [gpass_pt _ _ _ (fun x s => effT_pt _ dest tgt legal x s)]
    rcases wardPay_cases R c with e | ⟨x, rest, P, _, _, _, _, _, e⟩ <;> rw [e]
  · exact tmove_pt R _ c

theorem tplayT_pt (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), (tplayT R ctr cpy dest tgt legal ms c).ps.s.pt = c.ps.s.pt
  | [], _ => rfl
  | m :: ms, c => (tplayT_pt R ctr cpy dest tgt legal ms _).trans (tmoveT_pt R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    (m.apply R ctr cpy dest tgt legal X s).c.ps.s.pt = s.c.ps.s.pt := by
  show (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s.pt = s.c.ps.s.pt
  cases m with
  | t m =>
    have := tmoveT_pt R ctr cpy dest tgt legal m s.c
    cases m <;> exact this
  | block dp B => rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> rfl
  | band _ _ => rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    exact tmoveT_pt R ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap => exact window_pt R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> rfl

/-- THEOREM: the combat loop never changes the game's P/T rule -/
theorem cplay_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), (cplay R ctr cpy dest tgt legal X ms s).c.ps.s.pt = s.c.ps.s.pt
  | [], _ => rfl
  | m :: ms, s => (cplay_pt R X ctr cpy dest tgt legal ms _).trans (cmove_pt R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_pt (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : (entW R X p s).pt = s.pt := by
  show (entW0 R X p s).pt = s.pt
  unfold entW0; split
  · exact window_pt R.abil _ _ _
  · split <;> rfl

theorem advStepX_pt (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : (advStepX R X a fs).ps.s.pt = fs.ps.s.pt := by
  unfold advStepX; dsimp only; split
  · rfl
  · exact entW_pt R X _ _

theorem settleC_pt (R : Rules) (c : CS) : (settleC R c).ps.s.pt = c.ps.s.pt := by
  unfold settleC; split
  · rfl
  · exact window_pt R.abil _ _ _

theorem landC_pt (R : Rules) (c : CS) (pl i : Nat) : (landC R c pl i).ps.s.pt = c.ps.s.pt := by
  unfold landC; split
  · rfl
  · split <;> rfl

theorem fcstep_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s.pt = s.cc.c.ps.s.pt :=
    fun R' tg' m => (cmove_pt R' X ctr cpy dest tg' legal _ _).trans ((cmove_pt R' X ctr cpy dest tg' legal _ _).trans (cmove_pt R' X ctr cpy dest tg' legal m s.cc))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · exact cmove_pt R X ctr cpy dest tgt legal _ _
      · rfl
    · exact (settleC_pt R _).trans (advStepX_pt R _ a (fsOf s))
  · split
    · split
      · rfl
      · rename_i mv tg _
        have hp : (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by unfold preAct; split <;> rfl
        have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s.pt = cc.c.ps.s.pt :=
          fun R' tg' m cc => (cmove_pt R' X ctr cpy dest tg' legal _ _).trans ((cmove_pt R' X ctr cpy dest tg' legal _ _).trans (cmove_pt R' X ctr cpy dest tg' legal m cc))
        exact (hg _ _ _ _).trans hp
    · split; exact hcm _ _ _; rfl
    · split; exact hcm _ _ _; rfl
    · split; exact hcm _ _ _; rfl
    · split
      · exact (cmove_pt R X ctr cpy dest tgt legal _ _).trans (landC_pt R s.cc.c _ _)
      · rfl
    · split; exact hcm _ _ _; rfl
    · rfl
    · exact cmove_pt R X ctr cpy dest tgt legal _ _
    · exact cmove_pt R X ctr cpy dest tgt legal _ _
    · split
      · rfl
      · split
        · exact hcm _ _ _
        · rfl
    · exact hcm _ _ _

/-- THEOREM: whole games in the rules' turn order keep the P/T rule -/
theorem fcrun_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = s.cc.c.ps.s.pt
  | [], _ => rfl
  | i :: is, s => (fcrun_pt R X ctr cpy dest tgt legal a is _).trans (fcstep_pt R X ctr cpy dest tgt legal a s i)

theorem gstep_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold gstep; split
  · rfl
  · split
    · exact fcstep_pt R X ctr cpy dest tgt legal a s _
    · exact fcstep_pt R X ctr cpy dest tgt legal a s _

theorem grun_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = s.cc.c.ps.s.pt
  | [], _ => rfl
  | i :: is, s => (grun_pt R X ctr cpy dest tgt legal a is _).trans (gstep_pt R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_pt (pl : Nat) (s : WG) : (purge pl s).pt = s.pt := rfl

theorem purgeFold_pt : ∀ (l : List Nat) (s : WG),
    (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s).pt = s.pt
  | [], _ => rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    rw [purgeFold_pt ps]
    split <;> rfl

theorem purgeAll_pt (s : WG) : (purgeAll s).pt = s.pt := purgeFold_pt _ s

theorem purgeFC_pt (R : Rules) (s : FC) : (purgeFC R s).cc.c.ps.s.pt = s.cc.c.ps.s.pt :=
  (settleC_pt R (pcs s)).trans (purgeAll_pt s.cc.c.ps.s)

theorem annFC_pt (R ctr cpy dest tgt legal X) (s : FC) :
    (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold annFC; split
  · rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => cc.c.ps.s.pt = s.cc.c.ps.s.pt)
      (fun cc h => (cmove_pt _ X ctr cpy dest _ legal _ _).trans h)
      annFuel s.cc rfl

theorem lstep_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold lstep; split
  · rfl
  · split
    · exact (annFC_pt R ctr cpy dest tgt legal X _).trans ((purgeFC_pt R _).trans (cmove_pt R X ctr cpy dest tgt legal _ _))
    · exact (annFC_pt R ctr cpy dest tgt legal X _).trans ((purgeFC_pt R _).trans (gstep_pt R X ctr cpy dest tgt legal a s i))

/-- MAIN THEOREM: in whole games with players leaving, for any inputs and any cards, the
window's P/T rule (613 layers) is the one the game started with -/
theorem lrun_pt (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = s.cc.c.ps.s.pt
  | [], _ => rfl
  | i :: is, s => (lrun_pt R ctr cpy dest tgt legal X a is _).trans (lstep_pt R X ctr cpy dest tgt legal a s i)

end CR.PTFixed
