/-!
# 731 merged permanents / 702.140 mutate
* 731.2  merging puts the object on top or under; same object (731.2c: not new, no ETB, effects stay)
* 731.2a characteristics = topmost component's; 702.140e mutate: plus all abilities of every component
* 731.2d token only if the topmost component is a token
* 731.3? leaving the battlefield: every component goes (each card to the zone; tokens cease)
-/
namespace CR.Mrg

structure Comp where
  id : Nat
  token : Bool
  chars : Nat           -- characteristics other than abilities, as one id
  abils : List Nat

structure MP where
  objId : Nat           -- object identity stays (731.2c)
  comps : List Comp     -- head = topmost
  hne : comps ≠ []

def top (m : MP) : Comp := m.comps.head m.hne

def mergeOnTop (m : MP) (c : Comp) : MP := ⟨m.objId, c :: m.comps, by simp⟩
def mergeUnder (m : MP) (c : Comp) : MP := ⟨m.objId, m.comps ++ [c], by simp⟩

def chars (m : MP) : Nat := (top m).chars
def abils (m : MP) : List Nat := m.comps.flatMap (·.abils)
def isToken (m : MP) : Bool := (top m).token

theorem same_object (m : MP) (c : Comp) : (mergeOnTop m c).objId = m.objId ∧ (mergeUnder m c).objId = m.objId :=
  ⟨rfl, rfl⟩

theorem over_takes_chars (m : MP) (c : Comp) : chars (mergeOnTop m c) = c.chars := rfl
theorem under_keeps_chars (m : MP) (c : Comp) : chars (mergeUnder m c) = chars m := by
  obtain ⟨i, cs, h⟩ := m; cases cs with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- 702.140e: mutating (either side) keeps every old ability and adds the new ones -/
theorem keeps_abils (m : MP) (c : Comp) (a : Nat) (h : a ∈ abils m) : a ∈ abils (mergeOnTop m c) ∧ a ∈ abils (mergeUnder m c) := by
  simp only [abils, mergeOnTop, mergeUnder, List.flatMap_cons, List.flatMap_append, List.mem_append] at *
  exact ⟨Or.inr h, Or.inl h⟩

/-- 731.2d: a nontoken card mutated on top of a token makes a nontoken permanent -/
theorem token_by_top (m : MP) (c : Comp) : isToken (mergeOnTop m c) = c.token := rfl

/-- leaving: all components go; cards = components that aren't tokens -/
def leaves (m : MP) : List Nat := (m.comps.filter (!·.token)).map (·.id)
theorem leaves_all_cards (m : MP) (c : Comp) (hc : c ∈ m.comps) (ht : c.token = false) : c.id ∈ leaves m := by
  simp [leaves]; exact ⟨c, ⟨hc, ht⟩, rfl⟩
end CR.Mrg
