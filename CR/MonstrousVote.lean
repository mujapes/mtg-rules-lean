/-!
# GAP 115 (701.34b): proliferate in Two-Headed Giant: poison is shared per team, so the chooser
picks at most one player per team for poison.
# GAP 116 (701.37c): monstrosity X is stored on the permanent when it becomes monstrous
(not copiable); later abilities read that stored X.
# GAP 117 (701.38c): only instructions using the word "vote" are votes; vote triggers listen to
vote events only.
-/
namespace CR.MonstrousVote

/-- 2HG: choose poison-receivers; dedupe by team -/
def poisonTeams (chosen : List Nat) (teamOf : Nat → Nat) : List Nat :=
  (chosen.map teamOf).eraseDups

theorem one_per_team : poisonTeams [1, 2] (fun p => p / 2) = [0, 1] := by decide
theorem same_team_once : poisonTeams [2, 3] (fun p => p / 2) = [1] := by decide

structure Perm where
  monstrousX : Option Nat   -- set once when it becomes monstrous

def becomeMonstrous (p : Perm) (x : Nat) : Perm :=
  match p.monstrousX with
  | some _ => p        -- already monstrous: nothing happens (701.37b)
  | none => ⟨some x⟩

theorem x_stored : (becomeMonstrous ⟨none⟩ 3).monstrousX = some 3 := rfl
theorem only_once : becomeMonstrous ⟨some 3⟩ 5 = ⟨some 3⟩ := rfl

end CR.MonstrousVote
