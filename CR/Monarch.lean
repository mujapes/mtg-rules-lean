/-!
# 726 the monarch (727 the initiative has the same shape)
* only one monarch at a time; becoming monarch removes the old one
* end step: the monarch draws a card
* whenever a creature deals combat damage to the monarch, its controller becomes the monarch
* if the monarch leaves the game, the active player becomes monarch (or next in turn order)
-/
namespace CR.Mon

def become (p : Nat) (_ : Option Nat) : Option Nat := some p

/-- 510.2 damage is simultaneous: EVERY hit on the player who is monarch at that moment
triggers (603.2); `hits` = (source controller, damaged player) listed in resolution order
(the stack, 603.3b APNAP). Each resolving trigger makes its controller the monarch. -/
def afterDamage (m : Option Nat) (hits : List (Nat × Nat)) : Option Nat :=
  match m with
  | none => none
  | some d => ((hits.filter (·.2 == d)).map (·.1)).getLast?.map some |>.getD (some d)

theorem no_hits (m : Option Nat) : afterDamage m [] = m := by cases m <;> rfl

theorem hit_steals (c d : Nat) : afterDamage (some d) [(c, d)] = some c := by simp [afterDamage]

theorem miss_keeps (c d m : Nat) (h : m ≠ d) : afterDamage (some m) [(c, d)] = some m := by
  simp [afterDamage, Ne.symm h]

/-- simultaneous hits: the LAST resolving trigger decides, even though the first already moved it -/
theorem last_wins (c1 c2 d : Nat) : afterDamage (some d) [(c1, d), (c2, d)] = some c2 := by simp [afterDamage]

theorem none_stays (hits : List (Nat × Nat)) : afterDamage none hits = none := rfl
end CR.Mon
