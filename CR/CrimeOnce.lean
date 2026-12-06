/-!
# GAP 93 (700.13): when is a crime committed? Rulings settle it:
- "as they cast a spell, activate an ability, or put a triggered ability on the stack" (event
  at the end of 601.2 / 602.2 / 603.3),
- at most ONE crime per spell or ability, however many opposing targets,
- only the INITIAL targets count; changing targets later doesn't matter.
-/
namespace CR.CrimeOnce

structure SpellTargets where
  initial : List Bool   -- true = target is opponent / opponent's object / opp graveyard card
  current : List Bool

def crimes (s : SpellTargets) : Nat := if s.initial.any id then 1 else 0

theorem one_crime_many_targets : crimes ⟨[true, true, true], [true, true, true]⟩ = 1 := rfl
theorem retarget_irrelevant (c : List Bool) : crimes ⟨[false], c⟩ = 0 := rfl
theorem at_most_one (s : SpellTargets) : crimes s ≤ 1 := by
  unfold crimes; split <;> decide

end CR.CrimeOnce
