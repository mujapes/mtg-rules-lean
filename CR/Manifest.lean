/-!
# GAP 118 (701.40b): a manifested permanent may be turned face up for its mana cost only if the
CARD (physical, printed) is a creature card — current face-down characteristics don't matter.
# GAP 119 (701.40e): manifesting several cards = one at a time, each its own ETB event.
# GAP 120 (701.40g): a manifested instant/sorcery that "would turn face up" is revealed and
stays face down; nothing triggers on turning face up.
-/
namespace CR.Manifest

structure Card where
  printedCreature : Bool
  printedInstantSorcery : Bool

def canTurnUpForCost (c : Card) : Bool := c.printedCreature

theorem noncreature_card_cant : canTurnUpForCost ⟨false, false⟩ = false := rfl

/-- result of an attempt to turn face up: (nowFaceDown, triggersFaceUp) -/
def turnUp (c : Card) : Bool × Bool :=
  if c.printedInstantSorcery then (true, false) else (false, true)

theorem sorcery_stays_down : turnUp ⟨false, true⟩ = (true, false) := rfl

def manifestEvents (cards : List Card) : Nat := cards.length   -- one ETB each, sequentially

theorem three_events (a b c : Card) : manifestEvents [a, b, c] = 3 := rfl

end CR.Manifest
