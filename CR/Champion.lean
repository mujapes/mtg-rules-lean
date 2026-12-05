/-!
# 702.72 champion an [object] (linked abilities, 607)
"When this enters, sacrifice it unless you exile another [object] you control" and "When this
leaves the battlefield, return the exiled card to the battlefield under its owner's control."
607.2a: the second ability returns only the card exiled by the first (linked). A card that left
exile meanwhile is not returned (it's a new object, 400.7).
-/
namespace CR.Champ

structure S where
  championOnBf : Bool
  exiled : Option Nat          -- card exiled by THIS champion's first ability
  inExile : Nat → Bool

def enters (others : List Nat) (choice : Option Nat) (s : S) : S :=
  match choice with
  | some c => if others.contains c then { s with exiled := some c } else { s with championOnBf := false }
  | none => { s with championOnBf := false }

/-- returns the card id that comes back, if any -/
def leaves (s : S) : Option Nat := s.exiled.filter s.inExile

theorem no_choice_sacrificed (o : List Nat) (s : S) : (enters o none s).championOnBf = false := rfl
theorem illegal_choice_sacrificed (o : List Nat) (c : Nat) (s : S) (h : o.contains c = false) :
    (enters o (some c) s).championOnBf = false := by
  have : c ∉ o := by simpa using h
  simp [enters, this]

/-- linked (607.2a): only the championed card returns -/
theorem only_linked (s : S) (c : Nat) (h : leaves s = some c) : s.exiled = some c := by
  simp [leaves, Option.filter] at h; split at h <;> simp_all

theorem gone_not_returned (s : S) (c : Nat) (he : s.exiled = some c) (h : s.inExile c = false) : leaves s = none := by
  simp [leaves, he, Option.filter, h]
end CR.Champ
