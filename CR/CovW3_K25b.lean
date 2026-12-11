import CR.CovW3_K25
import CR.CovW3_K01
/-!
# W3 K25: several permanents conniving at the same time (701.50c)

"If multiple permanents are instructed to connive at the same time, the first player in APNAP order who
controls one of them chooses one of them and it connives first, then the second, and so on": the
connives are run one after another (CovW3_K25.conniveNE each), ordered by the APNAP rank of their
controllers (a stable sort: each player's own order as given = their choice).
-/
namespace CR.CovW3_K25b
open CR CR.Gm CR.GameValid CR.CovW3_K25

/-- (controller, permanent, discards) -/
abbrev CJob := Nat × Nat × List Nat

def apnapSort (n ap : Nat) (js : List CJob) : List CJob :=
  js.mergeSort fun a b => decide (rank n ap a.1 ≤ rank n ap b.1)

def runAll : List CJob → EffI
  | [] => .prims 0 []
  | j :: rest => .seq (conniveNE j.1 j.2.1 j.2.2) (runAll rest)

/-- 701.50c -/
def conniveMany (n ap : Nat) (js : List CJob) : EffI := runAll (apnapSort n ap js)

/-- THEOREM (701.50c, 101.4): the connives happen one at a time, in APNAP order of their controllers
(ranks never decrease along the order), each of the given ones exactly once -/
theorem connive_order (n ap : Nat) (js : List CJob) :
    (apnapSort n ap js).Pairwise (fun a b => rank n ap a.1 ≤ rank n ap b.1) ∧ (apnapSort n ap js).Perm js := by
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have h := List.pairwise_mergeSort (le := fun (a b : CJob) => decide (rank n ap a.1 ≤ rank n ap b.1))
    (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) js
  exact h.imp (fun hab => by simpa using hab)

/-- THEOREM (701.50c): the first in that order connives completely before the next one starts -/
theorem connive_first (j : CJob) (rest : List CJob) (g : Game) :
    (runAll (j :: rest)).run g = (runAll rest).run ((conniveNE j.1 j.2.1 j.2.2).run g) := rfl

end CR.CovW3_K25b
