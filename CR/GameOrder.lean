import CR.GameWin
/-!
# 603.3b: the player orders their own waiting triggers (explicit input)

The choice is a list of indices into the waiting list; it is accepted only if it is a
permutation of 0..n-1. Accepted or not, no waiting ability is lost or invented, and with
Window.own_order_kept each player's chosen order is the order their abilities go on the stack.
-/
namespace CR.Gm
open CR

def validIx (n : Nat) (ix : List Nat) : Bool := decide (ix.Perm (List.range n))

def reorder (s : WG) (ix : List Nat) : WG :=
  if validIx s.pend.length ix then { s with pend := ix.map fun i => s.pend.getD i ⟨0, (0, 0)⟩ } else s

theorem range_getD {α} (l : List α) (d : α) : (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem <;> simp
  intro i h _; simp [List.getElem?_eq_getElem h]

/-- nothing lost or invented by the player's ordering -/
theorem reorder_perm (s : WG) (ix : List Nat) : (reorder s ix).pend.Perm s.pend := by
  unfold reorder
  split
  · rename_i h
    have hp : ix.Perm (List.range s.pend.length) := by simpa [validIx] using h
    have := hp.map (fun i => s.pend.getD i ⟨0, (0, 0)⟩)
    rw [range_getD] at this
    exact this
  · exact List.Perm.refl _

/-- ordering triggers changes nothing else -/
theorem reorder_keeps (s : WG) (ix : List Nat) : (reorder s ix).g = s.g ∧ (reorder s ix).stack = s.stack := by
  unfold reorder; split <;> exact ⟨rfl, rfl⟩

end CR.Gm
