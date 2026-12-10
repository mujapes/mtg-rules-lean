/-!
# GAP 224 (702.165a-c): "printed below this one" = later in the object's PRINTED ability list
702.165b keeps the order of a copy's abilities, but 702.165c and the ruling
(~/mtg/rules/extra/rulings_text.txt:2879, GAPS 359) say abilities gained due to copy
effects are ignored: a copy (or copy token) grants nothing. R81 corrected the earlier
reading "copies grant the same abilities as the card".
-/
namespace CR.Backup2

/-- abilities granted by the backup ability at index `i`; `isCopy` = the object's abilities
come from a copy effect (none of them printed on it) -/
def granted {A} (isCopy : Bool) (abilities : List A) (i : Nat) : List A :=
  if isCopy then [] else abilities.drop (i + 1)

/-- a copy grants nothing, whatever its copiable abilities (165c + ruling) -/
theorem copy_grants_nothing {A} (l : List A) (i : Nat) : granted true l i = [] := rfl

/-- the original grants exactly the abilities after its backup ability -/
theorem original_below {A} (l : List A) (i : Nat) :
    (granted false l i).length = l.length - (i + 1) := by
  simp [granted]

end CR.Backup2
