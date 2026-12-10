import CR.SBAP3
/-!
# 104.3b, 119.6: a player with 0 or less life loses, on the loop's SBA check (R36)

* 104.3b "If a player's life total is 0 or less, that player loses the game the next time a player would
  receive priority. (This is a state-based action. See rule 704.)"
* 119.6 "If a player has 0 or less life, that player loses the game as a state-based action."
On SB.loses / SB.step (the loop's 704.3 check, run before every priority, 117.5).
-/
namespace CR.LifeZero
open CR CR.SB

/-- THEOREM (104.3b/119.6): life 0 or less: the player is one the SBA check makes lose -/
theorem zero_life_loses (p : Pl) (hl : p.lost = false) (h : p.life ≤ 0) : loses p = true := by
  unfold loses; simp [hl, h]

/-- THEOREM (704.3): such a player makes the SBA check apply -/
theorem check_applies (g : G) (p : Pl) (hp : p ∈ g.pls) (hl : p.lost = false) (h : p.life ≤ 0) :
    applies g = true := by
  unfold applies
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inl (Or.inl ⟨p, hp, zero_life_loses p hl h⟩)

/-- THEOREM (104.3b "loses the game"): after the SBA check that player has lost -/
theorem lost_after_check (g : G) (i : Nat) (p : Pl) (hp : g.pls[i]? = some p) (hl : p.lost = false)
    (h : p.life ≤ 0) : ((step g).pls[i]?).map (·.lost) = some true := by
  have hm : p ∈ g.pls := List.mem_of_getElem? hp
  unfold step
  rw [if_pos (check_applies g p hm hl h)]
  simp [hp, zero_life_loses p hl h]

end CR.LifeZero
