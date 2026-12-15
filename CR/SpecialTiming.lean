import CR.GameValidAllP4
/-!
# 117.1c timing of special actions on the loop's exile-from-hand special action (R35)

117.1c: "A player may take some special actions any time they have priority. A player may take other
special actions during their main phase any time they have priority and the stack is empty."
The loop's FIn.exileSA (plot 702.170a, foretell 702.143a: card data Rules.exSA, whose flag marks the
main-phase-and-empty-stack kind) is accepted only from the priority holder, only on their own turn,
and for the restricted kind only in a main phase with an empty stack; otherwise nothing happens.
-/
namespace CR.SpecialTiming
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- THEOREM (117.1c): a special action needs priority: from any other player the input changes nothing -/
theorem needs_priority (s : FC) (pl i k : Nat) (hd : s.cc.c.ps.stepDone = false) (hp : seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split
  · rename_i oa _
    rw [if_neg (by simp [hp])]
  · rfl

/-- THEOREM (117.1c second sentence): the main-phase kind outside a main phase does nothing -/
theorem restricted_main (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool)) (hd : s.cc.c.ps.stepDone = false)
    (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hr : oa.2.2.2 = true) (hk : R.exSAk oa.1.p.name k = 0)
    (hm : s.pos.step ≠ .main1 ∧ s.pos.step ≠ .main2) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf]
  rw [if_neg (by simp [saTime, hk, hr, hm.1, hm.2])]

/-- THEOREM (117.1c second sentence): the main-phase kind with a non-empty stack does nothing -/
theorem restricted_empty (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool)) (hd : s.cc.c.ps.stepDone = false)
    (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hr : oa.2.2.2 = true) (hk : R.exSAk oa.1.p.name k = 0) (hs : s.cc.c.ps.s.stack ≠ []) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf]
  have : s.cc.c.ps.s.stack.isEmpty = false := by cases h : s.cc.c.ps.s.stack <;> simp_all
  rw [if_neg (by simp [saTime, hk, hr, this])]

/-- THEOREM (117.1c first sentence): the unrestricted kind is not held to the main phase or an empty
stack: whenever its holder (the active player) can pay, the action is taken -/
theorem unrestricted_any_time (s : FC) (pl i k : Nat) (oa : GO × (Cost × Cost × Bool)) (hd : s.cc.c.ps.stepDone = false)
    (hf : saFind R s.cc.c.ps.s.g pl i k = some oa) (hr : oa.2.2.2 = false) (hk : R.exSAk oa.1.p.name k = 0)
    (hh : pl = s.cc.c.ps.holder) (ha : pl = s.pos.active) (hp : (payS s.cc.c pl oa.2.1).isSome = true)
    (hmv : ReplGame.moveOK s.cc.c.ps.s.g i (saOrigin s.cc.c.ps.s.g i) .exile = true) :
    fcstep R ctr cpy dest tgt legal X a s (.exileSA pl i k) =
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       { s.cc with c := setGame (saK (R.exSAk oa.1.p.name k) oa.1.owner s.cc.c.ps.s.g (saG s.cc.c.ps.s.g i oa.1.owner oa.2)) (saPaid s.cc.c pl oa.2.1) } } := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hf]
  subst hh; rw [if_pos (by simp [saTime, hk, hr, ← ha, hp, hmv])]

end CR.SpecialTiming
