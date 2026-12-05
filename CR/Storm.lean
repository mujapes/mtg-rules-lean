/-!
# 702.40 storm / 702.69 gravestorm as ONE "when you cast this, copy it N times" rule
* storm: N = spells cast before it this turn (by anyone)
* gravestorm: N = permanents put into a graveyard from the battlefield this turn
Copies are not cast (707.10, GameCopy.copy_not_cast): they don't add to the storm count.
Each instance triggers separately (702.40b).
-/
namespace CR.Storm

/-- spells cast this turn in order; storm count of the spell at position i -/
def stormCount (castLog : List Nat) (i : Nat) : Nat := min i castLog.length

/-- copies made: one trigger per instance, each with the count -/
def copies (instances n : Nat) : Nat := instances * n

/-- stack log of the turn: true = a spell was CAST, false = a copy was put on the stack.
storm counts only casts before this spell -/
def countCasts (log : List Bool) : Nat := (log.filter id).length

/-- copies (e.g. from an earlier storm) never raise a later storm count -/
theorem copies_not_counted (log : List Bool) (k : Nat) :
    countCasts (log ++ List.replicate k false) = countCasts log := by
  simp [countCasts, List.filter_append, List.filter_replicate]

theorem cast_counts (log : List Bool) : countCasts (log ++ [true]) = countCasts log + 1 := by
  simp [countCasts, List.filter_append]

/-- first spell of the turn: no copies -/
theorem first_none (log : List Nat) (k : Nat) : copies k (stormCount log 0) = 0 := by simp [copies, stormCount]

/-- the n-th spell (0-based, n ≤ log length) gets n copies per instance -/
theorem nth_spell (log : List Nat) (n k : Nat) (h : n ≤ log.length) : copies k (stormCount log n) = k * n := by
  simp [copies, stormCount, Nat.min_eq_left h]
end CR.Storm
