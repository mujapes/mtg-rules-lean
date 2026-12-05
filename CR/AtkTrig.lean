/-!
# attack-trigger keywords as one family ("whenever this creature attacks, ...")
* 702.86 annihilator N: defending player sacrifices N permanents (all they have if fewer)
* 702.91 battle cry: each OTHER attacking creature gets +1/+0
* 702.121 melee: +1/+1 for each opponent you attacked with any creatures this combat
* 702.105 dethrone: +1/+1 counter if it attacks the player with the most life or tied for most
Each instance triggers separately.
-/
namespace CR.AT

def annihilate (n perms : Nat) : Nat := min n perms
theorem annihilate_le (n p : Nat) : annihilate n p ≤ p := Nat.min_le_right _ _

/-- battle cry: bonus to attacker a from k battle-cry sources among attackers `srcs` -/
def battleCry (srcs : List Nat) (a : Nat) : Nat := (srcs.filter (· != a)).length
theorem cry_not_self (a : Nat) : battleCry [a] a = 0 := by simp [battleCry]
theorem cry_others (srcs : List Nat) (a : Nat) (h : a ∉ srcs) : battleCry srcs a = srcs.length := by
  simp only [battleCry]; congr 1; apply List.filter_eq_self.mpr; intro x hx; simp; intro e; exact h (e ▸ hx)

/-- melee: distinct opponents attacked -/
def melee (attacked : List Nat) : Nat := attacked.eraseDups.length

/-- dethrone: attacked player has the most life (ties count) -/
def dethrone (life : Nat → Int) (players : List Nat) (p : Nat) : Bool := players.all fun q => life q ≤ life p
theorem dethrone_tie (life : Nat → Int) (a b : Nat) (h : life a = life b) : dethrone life [a, b] a = true := by
  simp [dethrone, h]
theorem dethrone_most (life : Nat → Int) (ps : List Nat) (p : Nat) (h : dethrone life ps p = true) (q : Nat) (hq : q ∈ ps) :
    life q ≤ life p := by simp [dethrone] at h; exact h q hq
end CR.AT
