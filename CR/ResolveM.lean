import CR.GameEff
/-!
# R112: 608.2c / 101.3 on the machine's instruction runner (a LEAF)

`Gm.runPrims src g ps` is how the loop carries out a resolving object's primitive instructions.
-/
namespace CR.ResolveM
open CR CR.Gm

/-- THEOREM (608.2c): instructions are followed in the order written: the first part, then the rest -/
theorem steps_in_order (src : Nat) (g : Game) (a b : List Prim) :
    runPrims src g (a ++ b) = runPrims src (runPrims src g a) b := by
  simp [runPrims, List.foldl_append]

/-- THEOREM (101.3): an instruction that is impossible at the moment it is reached (it changes nothing)
is ignored and the remaining instructions are still followed -/
theorem impossible_skipped (src : Nat) (g : Game) (a b : List Prim) (i : Prim)
    (h : prim src (runPrims src g a) i = runPrims src g a) :
    runPrims src g (a ++ i :: b) = runPrims src g (a ++ b) := by
  rw [steps_in_order, steps_in_order]
  show (i :: b).foldl (prim src) (runPrims src g a) = _
  rw [List.foldl_cons, h]; rfl

end CR.ResolveM
