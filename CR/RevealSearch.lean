/-!
# GAP 103 (701.20a): a reveal lasts while its spell/trigger is on the stack, else until the next
time a player would receive priority -> reveal carries an expiry reference.
# GAP 104 (701.20d): reordering/shuffling a library gives revealed cards new object ids.
# GAP 105 (701.23b): hidden-zone search: "find a card WITH QUALITY" may fail (choice);
a search with no quality condition finds if present. Per-clause flag.
-/
namespace CR.RevealSearch

/-- shuffle: every card gets a fresh id (old id + offset) -/
def shuffleIds (ids : List Nat) (fresh : Nat) : List Nat := ids.map (· + fresh)

theorem new_ids (i f : Nat) (h : f ≠ 0) : shuffleIds [i] f ≠ [i] := by
  simp [shuffleIds]; omega

/-- search result given: hasMatch, isQualitySearch, playerChoosesToFind -/
def found (hasMatch quality chooses : Bool) : Bool :=
  hasMatch && (if quality then chooses else true)

theorem quality_may_fail : found true true false = false := rfl
theorem plain_must_find : found true false false = true := rfl
theorem none_none (q c : Bool) : found false q c = false := rfl

end CR.RevealSearch
