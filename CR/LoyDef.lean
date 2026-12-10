import CR.SBAP2
/-!
# 209.1 Loyalty, 210.1 Defense, 208.5, on the object data of the game (R19)

`Perm.loyP` / `Perm.defP` are the printed loyalty / defense numbers; `Perm.loyalty` /
`Perm.defense` the counters on a permanent (306.5b, 310.4b). An object becomes a new object on a
zone change through `Perm.reborn` (400.7).

* 209.1  a planeswalker card's printed loyalty is its loyalty off the battlefield, and the number
         of loyalty counters it enters with (reborn_loyalty: every zone change sets the counters
         to the printed number)
* 210.1  the same for a battle's defense (reborn_defense)
* 209.1/210.1 with 400.7: nothing of the old object's counters survives the move
         (reborn_counters)
* 208.5  power is a natural number field with default 0: an object with no value has power 0
         (power_default); 208.1 a zone change keeps printed power/toughness (reborn_pt)
-/
namespace CR.LoyDef
open CR CR.SB

theorem reborn_loyalty (p : Perm) : p.reborn.loyalty = p.loyP.getD p.loyalty := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

theorem reborn_loyalty_printed (p : Perm) (L : Nat) (h : p.loyP = some L) : p.reborn.loyalty = L := by
  rw [reborn_loyalty, h]; rfl

theorem reborn_defense (p : Perm) : p.reborn.defense = p.defP.getD p.defense := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

theorem reborn_defense_printed (p : Perm) (D : Nat) (h : p.defP = some D) : p.reborn.defense = D := by
  rw [reborn_defense, h]; rfl

/-- 209.1: the printed number itself is kept (it is a characteristic, 109.3) -/
theorem reborn_printed_kept (p : Perm) : p.reborn.loyP = p.loyP ∧ p.reborn.defP = p.defP := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

/-- 400.7: no counters and no damage carry over -/
theorem reborn_counters (p : Perm) :
    p.reborn.plus = 0 ∧ p.reborn.minus = 0 ∧ p.reborn.ctrs = [] ∧ p.reborn.damage = 0 ∧ p.reborn.lore = 0 := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

/-- moving twice gives the same counters as moving once (the printed number again) -/
theorem reborn_twice_loyalty (p : Perm) : p.reborn.reborn.loyalty = p.reborn.loyalty := by
  rw [reborn_loyalty, reborn_loyalty, (reborn_printed_kept p).1]
  cases h : p.loyP <;> simp [h, reborn_loyalty]

/-- 208.5 -/
theorem power_default (id ctrl : Nat) (t : Int) (d : Nat) (dt lg : Bool) (n : Nat) :
    ({ id := id, ctrl := ctrl, tough := t, damage := d, dt := dt, legend := lg, name := n } : Perm).power = 0 := rfl

/-- 208.1/400.7: printed power and toughness are kept by a zone change -/
theorem reborn_pt (p : Perm) : p.reborn.power = p.power ∧ p.reborn.tough = p.tough := by
  simp [Perm.reborn, Perm.clrF, Perm.setF, Perm.printed]

end CR.LoyDef
