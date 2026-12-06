import CR.PTDepend
import CR.PTFresh
/-!
# Whole games under the dependency-ordered P/T rule (613.4 + 613.6 + 613.8)
Same results as PTGame/PTFresh with `pt := PTDepend.ptD base sab ds` (GAPS 251): every input sequence keeps
every invariant, the rule stays ptD forever, and at every priority state no SBA applies to
the recomputed board.
-/
namespace CR.PTDependGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

theorem dep_game_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (base sab ds) (s : FC) (hs : PTFresh.FreshL R.table.n s)
    (hpt : s.cc.c.ps.s.pt = PTDepend.ptD base sab ds) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = PTDepend.ptD base sab ds ∧
    ((lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false →
      Gm.applies (Gm.setPT (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt
        (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g) = false) :=
  ⟨no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs.fresh is,
   (PTFixed.lrun_pt R ctr cpy dest tgt legal X a is s).trans hpt,
   PTFresh.layered_settled_ever R ctr cpy dest tgt legal X a s hs is⟩

end CR.PTDependGame
