import CR.PTSettled
/-!
# A fresh game under layers: start on the recomputed board

`GameMain.Fresh.sba` asks that no SBA applies to the STORED board. With layers the check that
matters reads the recomputed P/T. `FreshL` adds: the starting board already holds the
layered values (any card data can be brought there by one `setPT`, `layer_start`).
-/
namespace CR.PTFresh
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain

structure FreshL (n : Nat) (s : FC) : Prop where
  fresh : Fresh n s
  board : Gm.setPT s.cc.c.ps.s.pt s.cc.c.ps.s.g = s.cc.c.ps.s.g

/-- at the start, nothing is pending on the recomputed board either -/
theorem freshL_ready (n : Nat) (s : FC) (h : FreshL n s) :
    Gm.applies (Gm.setPT s.cc.c.ps.s.pt s.cc.c.ps.s.g) = false := by
  rw [h.board]; exact h.fresh.sba

/-- any start state, recomputed once, has a layered board (613 idempotence) -/
theorem layer_start (w : WG) : Gm.setPT w.pt (Gm.setPT w.pt w.g) = Gm.setPT w.pt w.g := w.ptIdem w.g


/-- THEOREM (117.5 + 613, whole games): from a fresh layered start, in every reached state
where a player can hold priority, no state-based action applies to the RECOMPUTED board -/
theorem layered_settled_ever (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) (s : FC)
    (hs : FreshL R.table.n s) (is : List FIn)
    (hd : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    Gm.applies (Gm.setPT (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt
      (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g) = false :=
  have ok := fresh_ok _ s hs.fresh
  PTSettled.lrun_settled_layered R ctr cpy dest tgt legal X a is s ok.1 ok.2.1 ok.2.2.1 (fun _ => hs.board) hd

end CR.PTFresh
