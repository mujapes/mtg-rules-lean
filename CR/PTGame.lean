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

namespace CR.PTGame
open CR CR.Gm

/-- the window always ends on a LAYERED board: recomputing it changes nothing -/
theorem window_board_layered (abil) (n a : Nat) (s : WG) :
    Gm.setPT (window (wsys abil) n a s).pt (window (wsys abil) n a s).g = (window (wsys abil) n a s).g := by
  obtain ⟨g1, hg⟩ := LayerWindow.Main.window_layered abil n a s
  rw [LayerWindow.Main.window_pt, hg, s.ptIdem]

/-- 117.5 under layers: after the window, no SBA applies to the RECOMPUTED board either
(the check that matters when static abilities change P/T) -/
theorem window_ready_layered (abil) (n a : Nat) (s : WG) :
    Gm.applies (Gm.setPT (window (wsys abil) n a s).pt (window (wsys abil) n a s).g) = false := by
  rw [window_board_layered]; exact (game_window_ready abil n a s).1

end CR.PTGame
