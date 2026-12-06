import CR.PTFixed
import CR.PTLayered
import CR.GameMain
/-!
# Whole games under the staged 613.4 P/T rule

A fresh game whose window state carries `PTLayered.ptL` (any static abilities, any CDAs, any
resolved effects) stays valid after EVERY input sequence (GameMain headline), and every reached
state still computes P/T by exactly that rule (PTFixed.lrun_pt): layers are never switched off.
-/
namespace CR.PTGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

theorem layered_game_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (base sab ds) (s : FC) (hs : Fresh R.table.n s)
    (hpt : s.cc.c.ps.s.pt = PTLayered.ptL base sab ds) (is : List FIn) :
    GameOK R.table.n (lrun R ctr cpy dest tgt legal X a is s) ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt = PTLayered.ptL base sab ds :=
  ⟨no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs is,
   (PTFixed.lrun_pt R ctr cpy dest tgt legal X a is s).trans hpt⟩

end CR.PTGame
