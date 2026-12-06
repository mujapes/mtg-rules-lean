/-!
# GAP 241 (733.4, 104.4b) settled from judge material, MTR 4.4 (~/mtg/rules/extra/mtr.txt:1122):
* a loop = a sequence repeating a state "identical in all relevant ways" (MTR, nondeterministic
  loops paragraph) -> CR/LoopDraw's state-repeat definition is the MTR's own definition;
* nobody can break it (all players choose "no action"/"continue indefinitely") -> draw;
* otherwise the game advances through the LOWEST number of iterations chosen and the player who
  chose it acts (receives priority / breaks the loop);
* non-repeating unbounded play is not a loop under the MTR: "the judge is the final arbiter" ->
  engine policy: step cap reported as a judge call, never a silent draw (Turing completeness).
-/
namespace CR.LoopMTR

/-- each player's answer: some n = stop/act after n iterations, none = continue forever -/
def resolveLoop (answers : List (Nat × Option Nat)) : Option (Nat × Nat) :=
  answers.foldl (fun best (p, a) =>
    match a, best with
    | none, b => b
    | some n, none => some (p, n)
    | some n, some (q, m) => if n < m then some (p, n) else some (q, m)) none

def isDraw (answers : List (Nat × Option Nat)) : Bool := (resolveLoop answers).isNone

theorem all_continue_draw (ps : List Nat) : isDraw (ps.map (·, none)) = true := by
  simp only [isDraw, Option.isNone_iff_eq_none, resolveLoop]
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa using ih

example : resolveLoop [(1, some 5), (2, some 3), (3, none)] = some (2, 3) := rfl
example : resolveLoop [(1, some 3), (2, some 3)] = some (1, 3) := rfl   -- tie: earlier in turn order

end CR.LoopMTR
