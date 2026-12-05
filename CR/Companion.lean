/-!
# 702.139 companion
* reveal before the game only if the starting deck meets the condition
* ONCE per game: your main phase, you have priority, stack empty: pay {3}, put it into your hand
  (special action, 116.2g)
* 139c after that it stays in the game (it can never become a companion again)
-/
namespace CR.Comp

structure S where
  revealed : Bool
  used : Bool := false

def canTake (s : S) (mainMine stackEmpty hasPrio : Bool) : Bool :=
  s.revealed && !s.used && mainMine && stackEmpty && hasPrio

def take (s : S) : S := { s with used := true }

theorem once (s : S) (a b c : Bool) : canTake (take s) a b c = false := by simp [canTake, take]
theorem not_revealed (s : S) (h : s.revealed = false) (a b c : Bool) : canTake s a b c = false := by simp [canTake, h]
theorem stack_nonempty (s : S) (a c : Bool) : canTake s a false c = false := by simp [canTake]
end CR.Comp
