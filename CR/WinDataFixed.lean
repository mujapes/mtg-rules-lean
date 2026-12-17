import CR.LayerWindow
import CR.LibFrame
import CR.LibStep
import CR.LibKeeps
set_option linter.deprecated false
/-!
# The window's trigger data (WG.wmode, wlegal, wmore, wonce) never changes over a whole game (R35, GAPS 332 (ii))

603.3c (modes chosen as a modal trigger is put on the stack, removal when no mode can be chosen),
603.2d (additional triggers), 603.2h (once each turn): the SBA-round trigger window reads them from
the window state WG (wmode, wlegal, wmore, wonce), because wsys takes only `abil`. No step of the loop
assigns these fields: every step updates the window state with `{ s with ... }`. So the data the game
starts with (the card data of the game's Rules: Rules.tmore/tonce, the modal choice and legality rule)
is the data every reachable state uses, for any cards, inputs and players leaving. This is the
honest feed: the four fields are set once, at the start, from the rules data, and the theorems below
prove that the loop never changes them (copy of CR/PTFixed's proof plan for WG.pt).
-/
namespace CR.Gm
/-- the window's trigger data -/
abbrev WG.wd (s : WG) := (s.wmode, s.wlegal, s.wmore, s.wonce, s.wif)   -- R36: + wif (603.4, GAPS 348)
end CR.Gm

namespace CR.WinDataFixed
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

theorem wstepL_wd (abil) (s : WG) : (wstepL abil s).wd = s.wd := by
  unfold wstepL wstep; split
  · rfl
  · rfl

theorem window_wd (abil) (n a : Nat) (s : WG) : (window (wsys abil) n a s).wd = s.wd := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => t.wd = s.wd)
    (fun t ht => (wstepL_wd abil t).trans ht) s rfl

theorem auraRes_wd (ts ok x) (s : WG) : (auraRes ts ok x s).wd = s.wd := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]

theorem cast_wd (cost sorc mp) (c : CS) (pl i : Nat) : (Gm.cast cost sorc mp c pl i).ps.s.wd = c.ps.s.wd := by
  unfold Gm.cast
  split; · rfl
  split; · rfl
  split; · rfl
  split <;> rfl

theorem activate_wd (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    (activate abil m c pl src k cs).ps.s.wd = c.ps.s.wd := by
  unfold activate actBf
  by_cases h1 : seatAllowed c.ps.s.g c.ps.holder pl = false
  · rw [if_pos h1]
  rw [if_neg h1]
  cases findBf c.ps.s.g src with
  | none =>
    rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
  | some o =>
    dsimp only
    by_cases h2 : o.p.ctrl ≠ pl
    · rw [if_pos h2]
    rw [if_neg h2]
    cases (abil o)[k]? with
    | none => rfl
    | some a =>
      dsimp only
      split; · rfl
      split; · rfl
      cases payS c pl (battlefieldActivationCost c.ps.s pl src k a) with
      | none => rfl
      | some p' =>
        dsimp only
        cases hq : payCtrs c.ps.s.g pl a.ctrC with
        | none => rfl
        | some g0 => rfl

theorem activateMana_wd (mab paying) (c : CS) (pl src k : Nat) :
    (activateMana mab paying c pl src k).ps.s.wd = c.ps.s.wd := by
  unfold activateMana
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rfl

theorem landC_wd (R : Rules) (c : CS) (pl i : Nat) : (landC R c pl i).ps.s.wd = c.ps.s.wd := by
  rcases landC_cases R c pl i with h | ⟨g', h⟩ <;> rw [h]

theorem copyWG_wd (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : (copyWG s t c lastKnown).wd = s.wd := by
  unfold copyWG; split <;> first | rfl | (split <;> rfl)
/-! ## the window, resolution, priority -/



theorem resolveTop_wd (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, (eff x s).wd = s.wd)
    (k a : Nat) (s : WG) : (resolveTopPrepared abil eff k a s).wd = s.wd := by
  unfold resolveTopPrepared; split
  · rfl
  · rw [window_wd, hE]

theorem gpass_wd (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, (eff x s).wd = s.wd) (p : PS) :
    (gpassPrepared t abil eff p).s.wd = p.s.wd := by
  unfold gpassPrepared; split
  · rfl
  · split
    · rfl
    · exact resolveTop_wd abil eff hE _ _ _

theorem leaveStack_wd (s : WG) (t : Nat) (z : Zone) : (leaveStack s t z).wd = s.wd := rfl

theorem effOf_wd (tbl : (Nat × Nat) → EffI) (x) (s : WG) : (effOf tbl x s).wd = s.wd := rfl

theorem effC_wd (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : (effC tbl x s).wd = s.wd := by
  unfold effC; split
  · rfl
  · show (counterWG _ _).wd = _; unfold counterWG; split <;> first | rfl | (split <;> rfl)

theorem effCC_wd (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    (effCC tbl x s).wd = s.wd := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (fun t => t.wd = s.wd)
      (fun t c lastKnown _ h => (copyWG_wd t _ (some c) lastKnown).trans h) (effC_wd _ x s)
  · rw [copyWG_wd]; exact effC_wd _ x s

theorem sxoRun_wd (s : WG) : (sxoRun s).wd = s.wd :=
  sxoRun_ind (fun a b => b.wd = a.wd) (fun _ => rfl) (fun _ _ _ a b => b.trans a) (fun _ => rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_wd t q.1 .exile
      · exact leaveStack_wd t q.1 .exile
    · exact leaveStack_wd t q.1 .exile) s

theorem effF_wd (tbl dest) (x) (s : WG) : (effF tbl dest x s).wd = s.wd := by
  unfold effF; split
  · simp only [resolveSpellExit, effOf, resolveSpellMove]
    rw [leaveStack_wd, sxoRun_wd]; exact effCC_wd tbl x s
  · exact (sxoRun_wd _).trans (effCC_wd tbl x s)

private theorem logResolution_wd (entry : Nat × Nat) (s : WG) :
    (logResolution entry s).wd = s.wd := rfl

theorem effT0_wd (tbl dest tgt legal) (x) (s : WG) : (effT0 tbl dest tgt legal x s).wd = s.wd := by
  unfold effT0; split
  · split
    · rfl
    · split
      · unfold counterWG; split <;> first | rfl | (split <;> rfl)
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]
  split
  · rw [logResolution_wd, auraRes_wd, effF_wd]; split <;> rfl
  · split <;> rfl

theorem effT_wd (tbl dest tgt legal) (x) (s : WG) : (effT tbl dest tgt legal x s).wd = s.wd :=
  effT0_wd tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem move_wd (R : Rules) (m : Move) (c : CS) : (m.apply R c).ps.s.wd = c.ps.s.wd := by
  cases m with
  | cast pl i => exact Move.cast_cases (fun c' => c'.ps.s.wd = c.ps.s.wd) R c pl i rfl (xsCast_cases (fun c' => c'.ps.s.wd = c.ps.s.wd) R pl c _ (cast_wd _ _ _ c pl i) (fun _ _ _ => cast_wd _ _ _ c pl i))
  | act pl src k cs => exact activate_wd _ _ c pl src k cs
  | mana pl src k paying => exact activateMana_wd _ _ c pl src k
  | pass => exact gpass_wd _ _ _ (fun x s => effOf_wd R.eff x s) c.ps

theorem tmove_wd (R : Rules) (m : TMove) (c : CS) : (m.apply R c).ps.s.wd = c.ps.s.wd := by
  cases m with
  | base m => exact move_wd R m c
  | check k active => exact window_wd R.abil k active _
  | _ => rfl

theorem tmoveT_wd (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    (m.applyT R ctr cpy dest tgt legal c).ps.s.wd = c.ps.s.wd := by
  unfold TMove.applyT; split
  · show (gpassPrepared _ _ _ (wardPay R c).ps).s.wd = c.ps.s.wd
    rw [gpass_wd _ _ _ (fun x s => effT_wd _ dest tgt legal x s)]
    rcases wardPay_cases R c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e]
  · exact tmove_wd R _ c

theorem tplayT_wd (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), (tplayT R ctr cpy dest tgt legal ms c).ps.s.wd = c.ps.s.wd
  | [], _ => rfl
  | m :: ms, c => (tplayT_wd R ctr cpy dest tgt legal ms _).trans (tmoveT_wd R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    (m.apply R ctr cpy dest tgt legal X s).c.ps.s.wd = s.c.ps.s.wd := by
  show (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s.wd = s.c.ps.s.wd
  cases m with
  | t m =>
    have := tmoveT_wd R ctr cpy dest tgt legal m s.c
    cases m <;> exact this
  | block dp B => rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> rfl
  | band _ _ => rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    exact tmoveT_wd R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap => exact window_wd R.abil _ _ _
  | fight dp asg => simp only [CMove.apply0]; split <;> rfl

/-- THEOREM: the combat loop never changes the window's trigger data -/
theorem cplay_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), (cplay R ctr cpy dest tgt legal X ms s).c.ps.s.wd = s.c.ps.s.wd
  | [], _ => rfl
  | m :: ms, s => (cplay_wd R X ctr cpy dest tgt legal ms _).trans (cmove_wd R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_wd (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : (entW R X p s).wd = s.wd := by
  show (entW0 R X p s).wd = s.wd
  unfold entW0; split
  · exact window_wd R.abil _ _ _
  · split <;> rfl


theorem thenW_wd (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : (thenW R X p src s).wd = s.wd := by
  unfold thenW; split
  · rfl
  · exact window_wd R.abil _ _ _

theorem advStepX_wd (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : (advStepX R X a fs).ps.s.wd = fs.ps.s.wd := by
  unfold advStepX; dsimp only; split
  · rfl
  · exact (entW_wd R X _ _).trans (thenW_wd R X _ _ _)

theorem settleC_wd (R : Rules) (c : CS) : (settleC R c).ps.s.wd = c.ps.s.wd := by
  unfold settleC; split
  · rfl
  · exact window_wd R.abil _ _ _

theorem fcstep_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.wd = s.cc.c.ps.s.wd :=
  Lib.fcstep_rel (fun a b => b.wd = a.wd) (fun _ => rfl) (fun h2 h1 => h2.trans h1) R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => rfl) (hpay := fun _ _ _ _ => rfl) (h93 := fun _ _ _ => rfl)
    (cmove_wd · X ctr cpy dest · legal) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (settleC_wd R)
    (fun X' fs => advStepX_wd R X' a fs) (landC_wd R) (fun mv _ _ => by cases mv <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => by unfold phyG; split <;> rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)

/-- THEOREM: whole games in the rules' turn order keep the window's trigger data -/
theorem fcrun_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wd = s.cc.c.ps.s.wd
  | [], _ => rfl
  | i :: is, s => (fcrun_wd R X ctr cpy dest tgt legal a is _).trans (fcstep_wd R X ctr cpy dest tgt legal a s i)

theorem gstep_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.wd = s.cc.c.ps.s.wd := by
  unfold gstep; split
  · rfl
  · split
    · exact fcstep_wd R X ctr cpy dest tgt legal a s _
    · exact GameValidAll.fcstepF_relW (fun a b => b.wd = a.wd) (fun _ => rfl) (fun h2 h1 => h2.trans h1) R ctr cpy dest tgt legal X a (fun s i => fcstep_wd R X ctr cpy dest tgt legal a s i) (fun _ _ _ => rfl) s i   -- R96

theorem grun_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wd = s.cc.c.ps.s.wd
  | [], _ => rfl
  | i :: is, s => (grun_wd R X ctr cpy dest tgt legal a is _).trans (gstep_wd R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_wd (pl : Nat) (s : WG) : (purge pl s).wd = s.wd := rfl

theorem purgeFold_wd : ∀ (l : List Nat) (s : WG),
    (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s).wd = s.wd
  | [], _ => rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    rw [purgeFold_wd ps]
    split <;> rfl

theorem purgeAll_wd (s : WG) : (purgeAll s).wd = s.wd := purgeFold_wd _ s

theorem purgeFC_wd (R : Rules) (s : FC) : (purgeFC R s).cc.c.ps.s.wd = s.cc.c.ps.s.wd :=
  (settleC_wd R (pcs s)).trans (purgeAll_wd s.cc.c.ps.s)

theorem annFC_wd (R ctr cpy dest tgt legal X) (s : FC) :
    (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s.wd = s.cc.c.ps.s.wd := by
  unfold annFC; split
  · rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => cc.c.ps.s.wd = s.cc.c.ps.s.wd)
      (fun cc h => (cmove_wd _ X ctr cpy dest _ legal _ _).trans h)
      annFuel s.cc rfl

/-- the "any time" day/night step keeps the trigger data -/
theorem dnFC_wd (X : RCtx) (t : FC) : (dnFC X t).cc.c.ps.s.wd = t.cc.c.ps.s.wd := rfl

theorem lstep_wd (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.wd = s.cc.c.ps.s.wd := by
  unfold lstep; split
  · rfl
  · split
    · exact (annFC_wd R ctr cpy dest tgt legal X _).trans ((purgeFC_wd R _).trans ((dnFC_wd X _).trans (cmove_wd R X ctr cpy dest tgt legal _ _)))
    · exact (annFC_wd R ctr cpy dest tgt legal X _).trans ((purgeFC_wd R _).trans ((dnFC_wd X _).trans (gstep_wd R X ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM: in whole games with players leaving, for any inputs and any cards, the
window's trigger data (wmode, wlegal, wmore, wonce) is the data the game started with -/
theorem lrun_wd (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wd = s.cc.c.ps.s.wd
  | [], _ => rfl
  | i :: is, s => (lrun_wd R ctr cpy dest tgt legal X a is _).trans (lstep_wd R X ctr cpy dest tgt legal a s i)

/-- THEOREM (603.2d/603.2h fed from the rules data): a game started with the window's multiplier and
once-each-turn data equal to the Rules' card data (Rules.tmore, Rules.tonce) has them in every state
of every run; the modal data (wmode, wlegal) likewise stay what the game started with; R36: so does the
intervening-if data (603.4, WG.wif = Rules.tif) -/
theorem lrun_rules (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) (is : List FIn) (s : FC)
    (hm : s.cc.c.ps.s.wmore = R.tmore) (ho : s.cc.c.ps.s.wonce = R.tonce) (hi : s.cc.c.ps.s.wif = R.tif) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wmore = R.tmore ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wonce = R.tonce ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wmode = s.cc.c.ps.s.wmode ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wlegal = s.cc.c.ps.s.wlegal ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.wif = R.tif := by
  have e := lrun_wd R ctr cpy dest tgt legal X a is s
  simp only [WG.wd, Prod.mk.injEq] at e
  exact ⟨e.2.2.1.trans hm, e.2.2.2.1.trans ho, e.1, e.2.1, e.2.2.2.2.trans hi⟩

end CR.WinDataFixed
