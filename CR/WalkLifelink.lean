/-!
# GAP 143 (702.14c): landwalk quality = predicate over land characteristics:
subtype / type / supertype, negation ("nonbasic"), conjunction ("snow swamp"). Unblockable iff the
defending player controls SOME land satisfying it.
# GAP 144 (702.15e): damage dealt simultaneously by several lifelink sources = one life-gain
EVENT PER SOURCE (so "whenever you gain life" triggers once per source), total unchanged.
-/
namespace CR.WalkLifelink

inductive Q | has (s : String) | non (q : Q) | both (a b : Q)

def sat (chars : List String) : Q → Bool
  | .has s => chars.contains s
  | .non q => !sat chars q
  | .both a b => sat chars a && sat chars b

def unblockable (q : Q) (defLands : List (List String)) : Bool := defLands.any (sat · q)

theorem walk_needs_land (q : Q) : unblockable q [] = false := rfl
theorem walk_mono (q : Q) (l : List String) (ls) (h : sat l q = true) : unblockable q (l :: ls) = true := by
  simp [unblockable, h]
example : unblockable (.both (.has "Snow") (.has "Swamp")) [["Swamp"]] = false := rfl
example : unblockable (.non (.has "Basic")) [["Basic","Forest"], ["Urborg"]] = true := rfl

/-- per-source events from a simultaneous damage batch: (source, damage, lifelink) -/
def gainEvents (batch : List (Nat × Nat × Bool)) : List Nat :=
  (batch.filter (fun b => b.2.2 && b.2.1 > 0)).map (·.2.1)

def sum : List Nat → Nat := List.foldr (· + ·) 0

theorem one_event_per_source (batch) : (gainEvents batch).length = (batch.filter (fun b => b.2.2 && b.2.1 > 0)).length := by
  simp [gainEvents]

example : gainEvents [(1,2,true),(2,3,true),(3,4,false)] = [2,3] := rfl
example : sum (gainEvents [(1,2,true),(2,3,true)]) = 5 := rfl

end CR.WalkLifelink
