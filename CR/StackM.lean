import CR.PileWin
/-!
# R112: 405.2 on the machine's priority window (a LEAF)

`CR.putAll` (Window) is how the loop's priority window puts the waiting triggered abilities on the stack.
-/
namespace CR.StackM
open CR

/-- THEOREM (405.2): the abilities the window puts on the stack all land on top of what was already
there: the old stack is untouched underneath, and the new part is exactly the waiting abilities -/
theorem put_on_top {τ : Type} (n active : Nat) (hn : 0 < n) (ws : List (Waiting τ)) (stack : List τ) :
    ∃ new, putAll n active ws stack = new ++ stack ∧ new.Perm (PileWin.groups n active ws).flatten := by
  rw [PileWin.putAll_eq_pushAll n active hn]; exact Pile.pushAll_old _ _

end CR.StackM
