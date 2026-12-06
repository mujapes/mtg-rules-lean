/-!
# GAP 232: 706.6 ignored rolls never happened — no retroactive un-triggering needed
Our rule: rolling N and the same ability's ignore instruction form ONE roll event; events are
emitted only for kept rolls, after the ignore is applied. So nothing ever triggers on an ignored
roll. Ties for lowest: the player picks WHICH index to drop (706.6), any lowest index is legal.
-/
namespace CR.Die

/-- drop the roll at index i (the chosen ignored roll) -/
def keep (rolls : List Nat) (i : Nat) : List Nat := rolls.eraseIdx i

/-- the events emitted for a roll event: one per kept roll -/
def events (rolls : List Nat) (ign : Option Nat) : List Nat :=
  match ign with
  | none => rolls
  | some i => keep rolls i

/-- legal ignore-lowest choice: index of a minimal roll -/
def lowestOK (rolls : List Nat) (i : Nat) : Prop :=
  ∃ h : i < rolls.length, ∀ r ∈ rolls, rolls[i] ≤ r

theorem one_fewer (rolls : List Nat) (i : Nat) (h : i < rolls.length) :
    (events rolls (some i)).length = rolls.length - 1 := by
  simp [events, keep, List.length_eraseIdx, h]

/-- ignoring one of two tied lowest rolls gives the same multiset of events either way -/
example : events [2, 5, 2] (some 0) = [5, 2] ∧ events [2, 5, 2] (some 2) = [2, 5] := by decide

theorem no_ignore (rolls : List Nat) : events rolls none = rolls := rfl
end CR.Die
