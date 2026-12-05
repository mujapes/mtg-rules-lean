/-!
# 702.99 cipher
* 99a if the spell is represented by a card (not a copy), you may exile it encoded on a creature you control
* "for as long as encoded: whenever that creature deals combat damage to a player, its controller
  may cast a copy of the card without paying" (copy cast, the card stays)
* 99c encoded while the card stays exiled AND the creature stays on the battlefield (control
  change or stops being a creature: still encoded)
-/
namespace CR.Ciph

def canEncode (isCard : Bool) (target : Option Nat) (yours : List Nat) : Bool :=
  isCard && match target with | some c => yours.contains c | none => false

def encoded (cardInExile creatureOnBf : Bool) : Bool := cardInExile && creatureOnBf

theorem copy_cant (t : Option Nat) (y : List Nat) : canEncode false t y = false := rfl
theorem creature_leaves (e : Bool) : encoded e false = false := by simp [encoded]
theorem card_leaves (b : Bool) : encoded false b = false := rfl
end CR.Ciph
