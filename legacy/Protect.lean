/-! Protection (702.16b-k). Model: a protection instance = predicate on source objects;
an object's protection = list of instances. DEBT checks (Damage 16e, Enchant/Equip
16c-d, Block 16f, Target 16b) all ask the same question: does any instance match the source.
Proved: (1) 702.16g/h/i — "from A and from B" behaves as two separate instances
(the check over the union is the OR of the checks); (2) 702.16j — "from everything"
absorbs all other instances; (3) order and duplicates of instances never matter. -/

variable {Src : Type}

abbrev Prot (Src : Type) := List (Src → Bool)

def stops (ps : Prot Src) (s : Src) : Bool := ps.any (· s)

theorem union (a b : Prot Src) (s : Src) : stops (a ++ b) s = (stops a s || stops b s) := by
  simp [stops, List.any_append]

def everything : Src → Bool := fun _ => true

theorem absorbs (ps : Prot Src) (s : Src) : stops (everything :: ps) s = true := by
  simp [stops, everything]

theorem comm (a b : Prot Src) (s : Src) : stops (a ++ b) s = stops (b ++ a) s := by
  simp [union, Bool.or_comm]

theorem dup (p : Src → Bool) (ps : Prot Src) (s : Src) :
    stops (p :: p :: ps) s = stops (p :: ps) s := by
  simp [stops]
