/-!
# GAP 235 (709.5b vs 709.3b): a Room spell on the stack has only the half being cast; the other
half's characteristics are absent there (explicit exception). On the battlefield both halves
exist, each locked/unlocked.
-/
namespace CR.RoomStack

inductive Zone | stack | battlefield | other deriving DecidableEq

def halves (z : Zone) (cast : Nat) : List Nat :=
  if z = .stack then [cast] else [0, 1]

theorem stack_one_half (c : Nat) : (halves .stack c).length = 1 := by simp [halves]
theorem bf_both : halves .battlefield 0 = [0, 1] := rfl

end CR.RoomStack
