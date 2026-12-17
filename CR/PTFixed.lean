import CR.LayerWindow
import CR.LibFrame
import CR.LibStep
import CR.LibKeeps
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
    (k a : Nat) (s : WG) : (resolveTopPrepared abil eff k a s).pt = s.pt := by
  unfold resolveTopPrepared; split
  · rfl
  · rw [window_pt, hE]

theorem gpass_pt (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, (eff x s).pt = s.pt) (p : PS) :
    (gpassPrepared t abil eff p).s.pt = p.s.pt := by
  unfold gpassPrepared; split
  · rfl
  · split
    · rfl
    · exact resolveTop_pt abil eff hE _ _ _

theorem leaveStack_pt (s : WG) (t : Nat) (z : Zone) : (leaveStack s t z).pt = s.pt := rfl

theorem copyWG_pt (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : (copyWG s t c lastKnown).pt = s.pt :=
  (Lib.copyWG_keeps s t c lastKnown).pt

theorem effOf_pt (tbl : (Nat × Nat) → EffI) (x) (s : WG) : (effOf tbl x s).pt = s.pt := rfl

theorem effC_pt (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : (effC tbl x s).pt = s.pt := by
  unfold effC; split
  · rfl
  · show (counterWG _ _).pt = _; unfold counterWG; split <;> first | rfl | (split <;> rfl)

theorem effCC_pt (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    (effCC tbl x s).pt = s.pt := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (fun t => t.pt = s.pt)
      (fun t c lastKnown _ h => (copyWG_pt t _ (some c) lastKnown).trans h) (effC_pt _ x s)
  · rw [copyWG_pt]; exact effC_pt _ x s

theorem sxoRun_pt (s : WG) : (sxoRun s).pt = s.pt :=
  sxoRun_ind (fun a b => b.pt = a.pt) (fun _ => rfl) (fun _ _ _ a b => b.trans a) (fun _ => rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_pt t q.1 .exile
      · exact leaveStack_pt t q.1 .exile
    · exact leaveStack_pt t q.1 .exile) s

theorem effF_pt (tbl dest) (x) (s : WG) : (effF tbl dest x s).pt = s.pt := by
  unfold effF; split
  · simp only [resolveSpellExit, effOf, resolveSpellMove]
    rw [leaveStack_pt, sxoRun_pt]; exact effCC_pt tbl x s
  · exact (sxoRun_pt _).trans (effCC_pt tbl x s)

theorem effT0_pt (tbl dest tgt legal) (x) (s : WG) : (effT0 tbl dest tgt legal x s).pt = s.pt := by
  unfold effT0; split
  · split
    · rfl
    · split
      · unfold counterWG; split <;> first | rfl | (split <;> rfl)
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]
  split
  · simp only [logResolution]; rw [auraRes_pt, effF_pt]; split <;> rfl
  · split <;> rfl

theorem effT_pt (tbl dest tgt legal) (x) (s : WG) : (effT tbl dest tgt legal x s).pt = s.pt :=
  effT0_pt tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_pt (cost sorc mp) (c : CS) (pl i : Nat) : (Gm.cast cost sorc mp c pl i).ps.s.pt = c.ps.s.pt :=
  (Lib.cast_keeps cost sorc mp c pl i).pt

theorem activate_pt (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : (activate abil m c pl src k cs).ps.s.pt = c.ps.s.pt :=
  (Lib.activate_keeps abil m c pl src k cs).pt

theorem activateMana_pt (mab paying) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.pt = c.ps.s.pt :=
  (Lib.activateMana_keeps mab paying c pl src k).pt

theorem move_pt (R : Rules) (m : Move) (c : CS) : (m.apply R c).ps.s.pt = c.ps.s.pt := by
  cases m with
  | cast pl i => exact Move.cast_cases (fun c' => c'.ps.s.pt = c.ps.s.pt) R c pl i rfl (xsCast_cases (fun c' => c'.ps.s.pt = c.ps.s.pt) R pl c _ (cast_pt _ _ _ c pl i) (fun _ _ _ => cast_pt _ _ _ c pl i))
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
  · show (gpassPrepared _ _ _ (wardPay R c).ps).s.pt = c.ps.s.pt
    rw [gpass_pt _ _ _ (fun x s => effT_pt _ dest tgt legal x s)]
    rcases wardPay_cases R c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e]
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
    exact tmoveT_pt R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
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


theorem thenW_pt (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : (thenW R X p src s).pt = s.pt := by
  unfold thenW; split
  · rfl
  · exact window_pt R.abil _ _ _

theorem advStepX_pt (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : (advStepX R X a fs).ps.s.pt = fs.ps.s.pt := by
  unfold advStepX; dsimp only; split
  · rfl
  · exact (entW_pt R X _ _).trans (thenW_pt R X _ _ _)

theorem settleC_pt (R : Rules) (c : CS) : (settleC R c).ps.s.pt = c.ps.s.pt := by
  unfold settleC; split
  · rfl
  · exact window_pt R.abil _ _ _

theorem landC_pt (R : Rules) (c : CS) (pl i : Nat) : (landC R c pl i).ps.s.pt = c.ps.s.pt :=
  (Lib.landC_keeps R c pl i).pt

theorem fcstep_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pt = s.cc.c.ps.s.pt :=
  Lib.fcstep_rel (fun a b => b.pt = a.pt) (fun _ => rfl) (fun h2 h1 => h2.trans h1) R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => rfl) (hpay := fun _ _ _ _ => rfl) (h93 := fun _ _ _ => rfl)
    (cmove_pt · X ctr cpy dest · legal) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (settleC_pt R)
    (fun X' fs => advStepX_pt R X' a fs) (landC_pt R) (fun mv _ _ => by cases mv <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => by unfold phyG; split <;> rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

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
    · exact GameValidAll.fcstepF_relW (fun a b => b.pt = a.pt) (fun _ => rfl) (fun h2 h1 => h2.trans h1) R ctr cpy dest tgt legal X a (fun s i => fcstep_pt R X ctr cpy dest tgt legal a s i) (fun _ _ _ => rfl) s i   -- R96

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

/-- R35: the "any time" day/night step keeps the P/T rule -/
theorem dnFC_pt (X : RCtx) (t : FC) : (dnFC X t).cc.c.ps.s.pt = t.cc.c.ps.s.pt := rfl

theorem lstep_pt (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold lstep; split
  · rfl
  · split
    · exact (annFC_pt R ctr cpy dest tgt legal X _).trans ((purgeFC_pt R _).trans ((dnFC_pt X _).trans (cmove_pt R X ctr cpy dest tgt legal _ _)))
    · exact (annFC_pt R ctr cpy dest tgt legal X _).trans ((purgeFC_pt R _).trans ((dnFC_pt X _).trans (gstep_pt R X ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM: in whole games with players leaving, for any inputs and any cards, the
window's P/T rule (613 layers) is the one the game started with -/
theorem lrun_pt (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = s.cc.c.ps.s.pt
  | [], _ => rfl
  | i :: is, s => (lrun_pt R ctr cpy dest tgt legal X a is _).trans (lstep_pt R X ctr cpy dest tgt legal a s i)

end CR.PTFixed
