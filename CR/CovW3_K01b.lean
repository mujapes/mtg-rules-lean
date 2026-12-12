import CR.GameValidAllP4
/-!
# W3 K01/K02: turn-based actions come first when a step begins (117.2c, 703.3), and leaving the combat
# phase removes everything from combat (511.3)
-/
namespace CR.CovW3_K01b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (117.2c, 703.3, 117.3a): entering a step that is not skipped, the loop first performs the
step's turn-based action (entW0), then collects what triggered (begT, on the step-begin event and the
action's events), and the active player is the one to get priority (holder = active, no passes) -/
theorem advance_enters (R : Rules) (X : RCtx) (a : Bool) (fs : FS) (h : skipsAt R a fs = false) :
    (advStepX R X a fs).ps.s =
      begT R.abil (pnext R a fs) (entW0 R X (pnext R a fs) (thenW R X (pnext R a fs) (thenSrc (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g) { (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s) with g := ReplGame.clrSk (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g }))
        R.tmore R.tonce (phEvs (pnext R a fs) (thenW R X (pnext R a fs) (thenSrc (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g) { (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s) with g := ReplGame.clrSk (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g }).g ++
          loreEvs (pnext R a fs) (thenW R X (pnext R a fs) (thenSrc (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g) { (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s) with g := ReplGame.clrSk (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs.ps.s).g }).g) ∧
    (advStepX R X a fs).ps.holder = (pnext R a fs).active ∧ (advStepX R X a fs).ps.passes = 0 := by
  simp [advStepX, h, entW]

/-- THEOREM (511.3, 506.4): when the loop leaves the combat phase (the next step is not a combat step:
attackers, blockers, combat damage or end of combat), no creature is attacking or blocking any more -/
theorem leave_combat (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt)
    (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hn : ((advStepX R (skipX R s X) a (fsOf s)).pos.step = .attackers || (advStepX R (skipX R s X) a (fsOf s)).pos.step = .blockers ||
      (advStepX R (skipX R s X) a (fsOf s)).pos.step = .damage || (advStepX R (skipX R s X) a (fsOf s)).pos.step = .endCombat) = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.atk = [] ∧ (fcstep R ctr cpy dest tgt legal X a s i).cc.blk = [] := by
  simp only [fcstep, hd, hh, if_true, Bool.false_eq_true, if_false, hn]
  exact ⟨rfl, rfl⟩

end CR.CovW3_K01b
