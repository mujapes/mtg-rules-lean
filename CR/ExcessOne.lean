/-!
# GAP 29 (120.4a vs 120.10): one definition of excess damage, from rulings
Rulings (Torch the Witness, Megatron, excess-damage trigger cards): with deathtouch 1 damage is
lethal, so anything above 1 is excess — for TRIGGERS too. So 120.10 implicitly uses the same
lethal-damage notion as 120.4a. General rule: excess = dealt - lethalRemaining, where
lethalRemaining = 1 with deathtouch, else toughness - marked (Nat subtraction clamps at 0).
-/
namespace CR.ExcessOne

def lethalRemaining (toughness marked : Nat) (deathtouch : Bool) : Nat :=
  if deathtouch then 1 else toughness - marked

def excess (dealt toughness marked : Nat) (dt : Bool) : Nat :=
  dealt - lethalRemaining toughness marked dt

/-- Torch the Witness ruling: 3 deathtouch damage to a 5-toughness creature -> 2 excess -/
theorem deathtouch_case : excess 3 5 0 true = 2 := rfl
/-- marked damage counts: 2 marked on a 4-toughness, dealt 3 -> 1 excess -/
theorem marked_case : excess 3 4 2 false = 1 := rfl
/-- excess never exceeds damage dealt -/
theorem le_dealt (d t m : Nat) (b : Bool) : excess d t m b ≤ d := Nat.sub_le _ _

end CR.ExcessOne
