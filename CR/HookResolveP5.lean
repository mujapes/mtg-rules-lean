import CR.HookResolveP4
set_option linter.deprecated false
/-!
# R65 (GAPS 340): discharging fcAct_tail_key's two hypotheses

trigC's post-move pass (708.9 reveal, 712.11a enter transformed) is written as an update of the
log, extension store and back-face list only: the object list is the old one, so hT holds
unconditionally (an object marked to enter transformed keeps its record; only `tback` changes).
The 117.5 check move is the 704/613 window (plus combat bookkeeping that never touches objects),
so window_key discharges hC under the caller's "no SBA applies to it" invariant.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem trigC_objs (abil fx once pre) (cc : CC) :
    (trigC abil fx once pre cc).c.ps.s.g.objs = cc.c.ps.s.g.objs := rfl

/-- 708.9 / 712.11a: the trigger step's post-move pass keeps every record -/
theorem trigC_keyK (R : Rules) (k) (pre) (c : CC) :
    KeyK k c.c.ps.s (trigC R.abil R.tmore R.tonce pre c).c.ps.s := by
  intro h; rw [trigC_objs]; exact h

/-- 117.5: the check move's objects are the window's -/
theorem check_objs (R : Rules) (ctr cpy dest tgt legal X) (n ap : Nat) (c : CC) :
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X c).c.ps.s.g.objs
      = (siegePriorityWindow R.abil n ap c.c.ps.s).g.objs := by
  simp only [CMove.apply, CMove.apply0, TMove.applyT, TMove.apply, prune, pruneRegenerated, absorbM, absorbR, isChk, absorb, absorbB,
    keepPriorAttackers, retireWalkerControlTargets, pruneChangedCreatureControllers, logC, setGame, absorbA]

theorem syncSiegePending_keyK (k : Nat × Zone × Bool × Nat × List Nat) (s : WG) :
    KeyK k s (syncSiegePending s) := by
  rintro ⟨o, ho, hk⟩
  refine ⟨syncSiegePendingObject s o, List.mem_map_of_mem ho, ?_⟩
  unfold syncSiegePendingObject
  split <;> exact hk

/-- THEOREM (117.5 + 704 + 613): the check move keeps a battlefield record k while no SBA kills it -/
theorem check_keyK (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield) (I : WG → Prop) (hpres : ∀ t, I t → I (wstepL R.abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (c : CC) (hI : I (syncSiegePending c.c.ps.s)) :
    KeyK k c.c.ps.s ((CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X c).c.ps.s := by
  intro h
  rw [check_objs]
  exact window_key R.abil R.table.n ap (syncSiegePending c.c.ps.s) k hz I hI hpres hsafe
    (syncSiegePending_keyK k c.c.ps.s h)

/-- THEOREM (one accepted input, 117.5 tail): a battlefield record present right after the move is
present after fcAct, as long as the "no SBA applies to it" invariant I holds at every state -/
-- VACUOUS (R74, hsafe_univ_false): superseded by fcAct_keyR
theorem fcAct_key (R : Rules) (ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (I : WG → Prop) (hI : ∀ c : CC, I c.c.ps.s) (hpres : ∀ t, I t → I (wstepL R.abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hk : ∃ o ∈ (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g.objs, keyOf o = k) :
    ∃ o ∈ (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g.objs, keyOf o = k :=
  fcAct_tail_key R ctr cpy dest tgt legal X ap m cc k (fun pre c => trigC_keyK R k pre c)
    (fun c => check_keyK R ctr cpy dest tgt legal X ap k hz I hpres hsafe c (hI { c with c := { c.c with ps := { c.c.ps with s := syncSiegePending c.c.ps.s } } })) hk

end CR.HookResolve
