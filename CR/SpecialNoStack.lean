import CR.GameValidAllP4
/-!
# 116.1, 116.2a, 116.3 on the loop's special-action inputs (R34)

116.1: special actions are taken by a player with priority and don't use the stack. 116.3: the player
who takes one receives priority afterward. The loop has two special-action inputs: the generic one
`FIn.sa pl k` (Rules.sa, 116.2b-m through leaf modules) and playing a land `FIn.land i` (116.2a).
Both change the game directly; the stack then only receives what the trigger window puts there
(the triggered abilities the action caused, 117.5): the action itself is never put on the stack, and
the priority holder stays the same.
-/
namespace CR.SpecialNoStack
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- THEOREM (116.1): a special action taken: the stack afterwards is the trigger window run on the
board the action made, with the stack exactly as it was before the action -/
theorem sa_no_stack (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hok : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && (R.sa k).ok s.pos s.cc.c.ps.s.g pl && (!(R.sa k).se || s.cc.c.ps.s.stack.isEmpty)) = true) :
    ∃ t : WG, t.stack = s.cc.c.ps.s.stack ∧
      (fcstep R ctr cpy dest tgt legal X a s (.sa pl k)).cc.c.ps.s.stack = (window (wsys R.abil) R.table.n s.pos.active t).stack := by
  refine ⟨(trigC R.abil R.tmore R.tonce s.cc.c.ps.s.g { s.cc with c := setGame ((R.sa k).run pl s.cc.c.ps.s.g) s.cc.c }).c.ps.s, rfl, ?_⟩
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, hok, ite_true]; rfl

/-- THEOREM (116.3): the player who took a special action still has priority afterwards -/
theorem sa_keeps_priority (s : FC) (pl k : Nat) (hd : s.cc.c.ps.stepDone = false) :
    (fcstep R ctr cpy dest tgt legal X a s (.sa pl k)).cc.c.ps.holder = s.cc.c.ps.holder := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- THEOREM (116.2a, 116.1): playing a land doesn't use the stack: the stack afterwards is the trigger
window run with the stack as it was -/
theorem land_no_stack (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (hm : mayLandF R s i = true)
    (hmv : ReplGame.moveOK s.cc.c.ps.s.g i .hand .battlefield = true) :
    ∃ t : WG, t.stack = s.cc.c.ps.s.stack ∧
      (fcstep R ctr cpy dest tgt legal X a s (.land i)).cc.c.ps.s.stack = (window (wsys R.abil) R.table.n s.pos.active t).stack := by
  refine ⟨(landC R s.cc.c (landActor s i) i).ps.s, ?_, ?_⟩
  · unfold landC; split
    · rfl
    · split <;> (try split) <;> rfl
  · simp only [fcstep, hd, Bool.false_eq_true, ite_false, hm, hmv, Bool.and_self, ite_true]; rfl

/-- THEOREM (116.3): after playing a land the same player has priority -/
theorem land_keeps_priority (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) :
    (fcstep R ctr cpy dest tgt legal X a s (.land i)).cc.c.ps.holder = s.cc.c.ps.holder := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split
  · show (landC R s.cc.c (landActor s i) i).ps.holder = _
    unfold landC; split
    · rfl
    · split <;> (try split) <;> rfl
  · rfl

end CR.SpecialNoStack
