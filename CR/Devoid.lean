/-!
# characteristic-defining keywords (604.3, layer 5 / layer 4 first in their layer, 613.3)
* 702.114 devoid: this object is colorless (in every zone)
* 702.73 changeling: this object is every creature type (in every zone)
They apply first within their layer; later effects (e.g. "becomes blue") still change the result.
-/
namespace CR.CDA

/-- layer 5 colors: CDA first, then other effects in timestamp order (each sets colors) -/
def colors (printed : List Nat) (devoid : Bool) (later : List (List Nat)) : List Nat :=
  later.foldl (fun _ c => c) (if devoid then [] else printed)

theorem devoid_colorless (p : List Nat) : colors p true [] = [] := rfl
theorem later_wins (p c : List Nat) (d : Bool) : colors p d [c] = c := rfl

def allTypes : List Nat := List.range 300   -- stand-in for the full creature type list (205.3m)
def types (printed : List Nat) (changeling : Bool) : List Nat := if changeling then allTypes else printed
theorem changeling_has (t : Nat) (h : t < 300) : t ∈ types [] true := by simp [types, allTypes, h]
end CR.CDA
