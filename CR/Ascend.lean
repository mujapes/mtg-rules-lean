/-!
# 702.131 ascend / the city's blessing
* 131a spell: on resolution, if you control ≥ 10 permanents, get the blessing
* 131b permanent: any time you control ≥ 10 permanents (static, checked continuously)
* for the rest of the game: never lost, even if permanent count drops later
* 131c any number of players can have it
-/
namespace CR.Asc

def check (hasAscend : Bool) (count : Nat) (blessed : Bool) : Bool := blessed || (hasAscend && decide (10 ≤ count))

theorem never_lost (a : Bool) (c : Nat) : check a c true = true := by simp [check]
theorem nine_not (b : Bool) : check true 9 b = b := by simp [check]
theorem ten_gets (b : Bool) : check true 10 b = true := by simp [check]

/-- over any sequence of permanent counts, once blessed stays blessed -/
def run (a : Bool) : List Nat → Bool → Bool
  | [], b => b
  | c :: r, b => run a r (check a c b)

theorem run_monotone (a : Bool) (cs : List Nat) : run a cs true = true := by
  induction cs with
  | nil => rfl
  | cons c r ih => simp [run, check, ih]

/-- without ascend, never gets the blessing from counting -/
theorem no_ascend (cs : List Nat) : run false cs false = false := by
  induction cs with
  | nil => rfl
  | cons c r ih => simp [run, check, ih]
end CR.Asc
