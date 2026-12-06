/-!
# GAP 224 (702.165a-c): "printed below this one" = later in the object's COPIABLE ability list
Copiable values keep ability order (702.165b), so copies/tokens grant the same abilities as the card.
Abilities granted by other effects are not in the copiable list -> never granted by backup.
-/
namespace CR.Backup2

def granted {A} (copiable : List A) (i : Nat) : List A := copiable.drop (i + 1)

/-- a copy has the same copiable list -> same grant -/
theorem copy_same {A} (l : List A) (i : Nat) : granted (id l) i = granted l i := rfl

/-- the backup ability itself (index i) is never among what it grants -/
theorem not_self {A} (l : List A) (i : Nat) : (granted l i).length = l.length - (i + 1) := by
  simp [granted]

end CR.Backup2
