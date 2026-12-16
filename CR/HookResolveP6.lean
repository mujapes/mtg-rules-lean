import CR.HookResolveP5
set_option linter.deprecated false
/-!
# R65 (GAPS 340): a record made by an accepted pass survives fcstep and gstep

fcstep's .m .pass branch (stepDone false, the pass not blocked by 602.5b checks) runs preAct and then
fcAct with rulesC (effLoop as eff). The record the pass's move leaves survives (fcAct_key). gstep
feeds the same branch when the player is out (800.4a forced pass) or passes.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (117.5 tail via fcstep): an accepted pass keeps a battlefield record k its move made -/
-- VACUOUS (R74, hsafe_univ_false): superseded by gstep_pass_keyR
theorem fcstep_pass_key (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (tg : Option (List Tgt))
    (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) tg) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) tg) .pass) = false)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (I : WG → Prop) (hI : ∀ c : CC, I c.c.ps.s) (hpres : ∀ t, I t → I (wstepL (rulesC s R).abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hk : ∃ o ∈ (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
                 (preAct s (actTg (tgtC s tgt) tg) .pass).cc).c.ps.s.g.objs, keyOf o = k) :
    ∃ o ∈ (fcstep R ctr cpy dest tgt legal X a s (.m .pass tg)).cc.c.ps.s.g.objs, keyOf o = k := by
  have h := fcAct_key (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active (.t (.base .pass))
    (preAct s (actTg (tgtC s tgt) tg) .pass).cc k hz I hI hpres hsafe hk
  unfold fcstep; rw [if_neg (by simp [hd])]; dsimp only; rw [if_neg (by simp [hb, actOpponentChoiceBad])]; exact h

/-- THEOREM (800.4a + 117.5 via gstep): when the game is not over and the input is a pass (or the
player has left, so the input is a forced pass), the record survives -/
-- VACUOUS (R74, hsafe_univ_false): superseded by gstep_pass_keyR
theorem gstep_pass_key (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hi : out s = true ∨ i = .m .pass none)
    (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (I : WG → Prop) (hI : ∀ c : CC, I c.c.ps.s) (hpres : ∀ t, I t → I (wstepL (rulesC s R).abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hk : ∃ o ∈ (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
                 (preAct s (actTg (tgtC s tgt) none) .pass).cc).c.ps.s.g.objs, keyOf o = k) :
    ∃ o ∈ (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs, keyOf o = k := by
  have h := fcstep_pass_key R ctr cpy dest tgt legal X a s none hd hb k hz I hI hpres hsafe hk
  unfold gstep; rw [if_neg (by simp [hg])]
  by_cases ho : out s = true
  · rw [if_pos ho]; exact h
  · rw [if_neg ho]; rcases hi with hi | hi
    · exact absurd hi ho
    · subst hi; exact h

end CR.HookResolve
