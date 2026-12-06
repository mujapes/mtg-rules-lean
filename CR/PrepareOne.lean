/-!
# GAP 237 (723.3c vs 702.26d): phasing in "prepared" creates a prepare copy in exile
Repeated phase out/in would stack copies. Engine decision (no ruling found):
one live prepare copy per permanent; creating replaces the old one.
Model: map permanent id -> optional copy id.
-/
namespace CR.PrepareOne

abbrev Copies := List (Nat × Nat)   -- (permanent, copy)

def create (cs : Copies) (perm cp : Nat) : Copies :=
  (perm, cp) :: cs.filter (fun e => e.1 != perm)

def countFor (cs : Copies) (perm : Nat) : Nat := (cs.filter (fun e => e.1 == perm)).length

theorem at_most_one (cs : Copies) (perm cp : Nat) : countFor (create cs perm cp) perm = 1 := by
  simp [countFor, create, List.filter_filter]

/-- twice phasing in: still one copy -/
theorem twice (perm a b : Nat) : countFor (create (create [] perm a) perm b) perm = 1 :=
  at_most_one _ _ _

end CR.PrepareOne
