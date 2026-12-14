import CR.HookResolveP3
set_option linter.deprecated false
/-!
# R64 (GAPS 340): an object's record through fcAct's tail (after the move)

fcAct = fcAgain (fcRound (annW (tchPrune (withEvs (move))))). withEvs / tchPrune / annW never touch
the objects (only the event log, the touched list, the stack of triggers and their records), so a
battlefield record k survives them unconditionally. The two places that may change it are explicit
hypotheses: trigC (708.9 reveal / 712.11a enter-transformed postMove) and the 117.5 check move
(704 SBAs, 613 layers: window_key discharges it when no SBA kills the object).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- "record k present in a implies present in b" -/
def KeyK (k : Nat × Zone × Bool × Nat × List Nat) (a b : WG) : Prop :=
  (∃ o ∈ a.g.objs, keyOf o = k) → ∃ o ∈ b.g.objs, keyOf o = k

theorem annW_objs (gr tgt legal) (cc : CC) (es : List Event) :
    (annW tgt legal (tchPrune gr (withEvs cc es))).c.ps.s.g.objs = cc.c.ps.s.g.objs := by
  simp only [annW, tchPrune, withEvs, setGame]

/-- THEOREM (117.5 tail of one accepted input): a record present right after the move is present
after fcAct, given trigC (hT) and the check move (hC) keep it -/
-- SUSPECT (R76, ∀-state hC, unsat not proved): superseded by HookResolveP14.fcAct_keyR
theorem fcAct_tail_key (R : Rules) (ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (k)
    (hT : ∀ pre (c : CC), KeyK k c.c.ps.s (trigC R.abil R.tmore R.tonce pre c).c.ps.s)
    (hC : ∀ c : CC, KeyK k c.c.ps.s ((CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X c).c.ps.s)
    (hk : ∃ o ∈ (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g.objs, keyOf o = k) :
    ∃ o ∈ (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g.objs, keyOf o = k := by
  have hr : ∀ pre c : CC, KeyK k c.c.ps.s (fcRound R ctr cpy dest tgt legal X ap pre c).c.ps.s :=
    fun pre c h => hC _ (hT _ c h)
  let c0 := capply R ctr cpy dest tgt legal X m cc
  let c1 := annW tgt legal (tchPrune R.trinst (withEvs c0 (moveEvents tgt m cc c0)))
  have h0 : ∃ o ∈ c1.c.ps.s.g.objs, keyOf o = k := by
    rw [show c1.c.ps.s.g.objs = c0.c.ps.s.g.objs from annW_objs _ _ _ _ _]; exact hk
  let c2 := fcRound R ctr cpy dest tgt legal X ap cc c1
  have h2 := hr cc c1 h0
  have h3 : ∃ o ∈ (annW tgt legal (tchPrune R.trinst c2)).c.ps.s.g.objs, keyOf o = k := by
    rw [show (annW tgt legal (tchPrune R.trinst c2)).c.ps.s.g.objs = c2.c.ps.s.g.objs from by
      simp only [annW, tchPrune, withEvs, setGame]]; exact h2
  exact hr c2 _ h3

end CR.HookResolve
