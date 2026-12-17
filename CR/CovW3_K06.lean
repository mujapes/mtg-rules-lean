import CR.GameValidStackP8
/-!
# W3 K06: all players passing in succession resolves the top of the stack (608.1)

On the loop the pass input of the priority holder is TMove .base .pass, applied with the loop's
resolution table (GamePass.gpassPrepared with effT of the rules): when everybody has passed in succession
(passes + 1 = number of players) and the stack is not empty, exactly the top entry is taken off the
stack and its effect is applied, then the 117.5 window runs; with fewer passes, priority only moves on.
-/
namespace CR.CovW3_K06
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (608.1, 117.4): when all players have passed in succession with x on top of the stack, the
game is the window after x's effect applied to the stack without x; nothing else resolves -/
theorem all_pass_resolves_top (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS)
    (x : Nat × Nat) (rest : List (Nat × Nat)) (hs : p.s.stack = x :: rest) (h : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) :
    (gpassPrepared t abil eff p).s = window (wsys abil) t.n p.active (eff x { p.s with stack := rest }) := by
  unfold gpassPrepared; rw [if_neg h, hs]; simp only; unfold resolveTopPrepared; rw [hs]

/-- THEOREM (608.1, 117.3d): before everybody has passed, nothing resolves: the game is unchanged and
priority goes to the next player -/
theorem pass_before_all (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS)
    (h : passesAfterInput t.n p < passLimit t.n p.s.g) : (gpassPrepared t abil eff p).s = p.s := (gpass_prepared_rotates t abil eff p h).2

end CR.CovW3_K06
