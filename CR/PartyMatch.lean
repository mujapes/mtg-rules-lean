/-!
# GAP 91 (700.8b): party size = maximum matching of creatures to the 4 roles
(Cleric, Rogue, Warrior, Wizard), each creature filling at most one role. Greedy is wrong
(a Cleric-Rogue taking Cleric can block a Cleric-only creature). Engine: brute force over roles.
-/
namespace CR.PartyMatch

abbrev Creature := List Nat   -- roles 0..3 it can fill

/-- best party using roles `rs`, creatures `cs`: try every creature for the first role, or skip it -/
def best : List Nat → List Creature → Nat
  | [], _ => 0
  | r :: rs, cs =>
    let skip := best rs cs
    let tries := (List.range cs.length).map (fun i =>
      if (cs.getD i []).contains r then 1 + best rs (cs.eraseIdx i) else 0)
    tries.foldl max skip

def party (cs : List Creature) : Nat := best [0, 1, 2, 3] cs

/-- greedy trap: [Cleric+Rogue], [Cleric] -> 2, not 1 -/
theorem greedy_trap : party [[0, 1], [0]] = 2 := by decide
/-- a changeling alone fills one role -/
theorem one_changeling : party [[0, 1, 2, 3]] = 1 := by decide
theorem full_party : party [[0], [1], [2], [3], [0]] = 4 := by decide

end CR.PartyMatch
