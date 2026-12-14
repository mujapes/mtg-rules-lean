import CR.GameValidAllP5
/-!
# 601.2e / 734.1: an illegal cast proposal leaves the game as it was, on the loop's castC (R21)

The loop checks a cast proposal as a whole before anything happens: the object must be castable by
the proposer (hand card of the priority holder or a free-cast permission, findCast), and the
announcement must pass every check (choiceOK: mode/X/targets incl. 305.9, 115.3, 115.5;
costChoiceOK 601.2b; divChoiceOK 601.2d; freeChoiceOK 608.2g; 205.4e since R21). If any part fails
the whole input is a no-op: the loop's state is exactly the state before the proposal (601.2e,
"the game returns to the moment before the casting of that spell was proposed"; 734.1).
-/
namespace CR.IllegalCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 601.2e: nothing castable under that index: nothing happens -/
theorem nothing_to_cast (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = none)
    (hg : gyUse R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  have e : gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = s.cc.c.ps.s.g := by
    unfold gyP; rw [if_neg (by simp [hg])]
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, e, hf]

/-- 601.2e/601.6/734.1: a proposal failing any of the announcement checks (including those that make the player no longer allowed to cast it once the proposal is complete, e.g. 205.4e) reverts completely -/
theorem reverts (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : (gyChoiceOK (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name alt && choiceOK (ckR R o) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg && costChoiceOK (ckR R o) o.p.name alt adds &&
            divChoiceOK (ckR R o) o.p.name md tg dv &&
            freeChoiceOK (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) x alt &&
            !legCastBad s.cc.c (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  cases ha : auraTargetsOK s.cc.c.ps.s o (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) false tg <;>
    cases he : exileCastQualityOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o <;>
    cases hp : castCostProhibited R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i <;>
    simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, chR_up,
      castCostProhibited_ckR, he, ha, hp, Bool.not_false, Bool.not_true, Bool.true_and, hc, Bool.and_false, Bool.false_and]

/-- 601.2e: the division check alone (601.2d) -/
theorem bad_division (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hv : divChoiceOK R o.p.name md tg dv = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s :=
  reverts R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf (by have hv' : divChoiceOK (ckR R o) o.p.name md tg dv = false := hv; simp [hv'])

/-- 601.2e: the free-cast check alone (608.2g, and R31 the lasting permissions of 701.65a: no alternative cost, X = 0) -/
theorem bad_free (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hv : freeChoiceOK (frL s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) x alt = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s :=
  reverts R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf (by simp [hv])

end CR.IllegalCast
