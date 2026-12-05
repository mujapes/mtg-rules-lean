/-! Melded pair (HOLES #236): 713.8d "applying one of those replacement effects to one
of the two cards affects both cards" vs the general reading that a replacement only
modifies objects matching its description (614.1, 614.6).
Proved: (1) the two readings disagree on a concrete pair (creature card + land card,
"if a creature card would go to a graveyard, exile it instead");
(2) the perfected rule "if it matches at least one card, it applies to both"
agrees with the general rule whenever both halves match alike (uniqueness not proved). -/

structure Card where
  creature : Bool
deriving DecidableEq

/-- general rule: a card is affected iff it matches -/
def affGen (m : Card → Bool) (c : Card) : Bool := m c

/-- 713.8d: the pair moves together if the effect is applied to either card -/
def aff713 (m : Card → Bool) (a b : Card) : Bool × Bool :=
  let any := m a || m b
  (any, any)

def isCreature (c : Card) : Bool := c.creature
def garrison : Card := ⟨true⟩
def battlements : Card := ⟨false⟩

/-- 1. disagreement on the land half -/
theorem disagree :
    affGen isCreature battlements ≠ (aff713 isCreature garrison battlements).2 := by
  decide

/-- 2. the perfected rule = 713.8d; on a pair where both halves match the same way,
it coincides with the general rule (refinement). -/
theorem agree_when_uniform (m : Card → Bool) (a b : Card) (h : m a = m b) :
    aff713 m a b = (affGen m a, affGen m b) := by
  simp [aff713, affGen, h]
