/-!
# 701.14 fight
* 701.14a each creature deals damage equal to its power to the other
* 701.14b if either is no longer on the battlefield (or not a creature), no damage is dealt
* 701.14c a creature fighting itself deals damage to itself twice (2x power)
Result = list of (source, target, amount) damage events, dealt simultaneously (120 rules).
-/
namespace CR.Fight

def fight (onBf : Nat → Bool) (pow : Nat → Nat) (a b : Nat) : List (Nat × Nat × Nat) :=
  if onBf a && onBf b then [(a, b, pow a), (b, a, pow b)] else []

theorem fight_gone (onBf : Nat → Bool) (pow : Nat → Nat) (a b : Nat) (h : onBf a = false ∨ onBf b = false) :
    fight onBf pow a b = [] := by
  rcases h with h | h <;> simp [fight, h]

/-- 701.14c: fighting itself = two events to itself, total 2x power -/
theorem fight_self (onBf : Nat → Bool) (pow : Nat → Nat) (a : Nat) (h : onBf a = true) :
    ((fight onBf pow a a).map (·.2.2)).sum = 2 * pow a := by
  simp [fight, h]; omega

/-- symmetric: fight a b and fight b a deal the same events -/
theorem fight_symm (onBf : Nat → Bool) (pow : Nat → Nat) (a b : Nat) :
    (fight onBf pow a b).Perm (fight onBf pow b a) := by
  unfold fight; rw [Bool.and_comm]; split
  · exact List.Perm.swap _ _ []
  · exact List.Perm.refl _

/-- each creature is the source of exactly the damage of its own power -/
theorem fight_sources (onBf : Nat → Bool) (pow : Nat → Nat) (a b : Nat) :
    ∀ e ∈ fight onBf pow a b, e.2.2 = pow e.1 := by
  unfold fight; split <;> simp
end CR.Fight
