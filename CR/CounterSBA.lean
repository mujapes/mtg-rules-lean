import CR.Game
/-!
# 122.1e, 122.1f, 122.1g: what loyalty, poison and defense counters do, on the loop's SBA check (R36)

* 122.1e "... A planeswalker with 0 loyalty is put into its owner's graveyard as a state-based action."
* 122.1f "If a player has ten or more poison counters, that player loses the game as a state-based action.
  ... A player is 'poisoned' if they have one or more poison counters."
* 122.1g "... A Siege battle with 0 defense is put into its owner's graveyard if it isn't the source of an
  ability that has triggered but not yet left the stack. A non-Siege battle with 0 defense is put into its
  owner's graveyard."
Stated on SB.dies / SB.loses, the loop's 704.3 check (counts: Perm.loyalty, Pl.poison, Perm.defense).
The non-Siege sentence of 122.1g is NOT on the loop (dies has only the Siege clause; GAPS 349).
-/
namespace CR.CounterSBA
open CR CR.SB

/-- THEOREM (122.1e): a planeswalker with no loyalty counters is put away by the SBA check -/
theorem zero_loyalty (g : G) (o : Perm) (hp : o.pw = true) (hl : o.loyalty = 0) : dies g o = true := by
  unfold dies; simp [hp, hl]

/-- THEOREM (122.1f): ten or more poison counters: the player loses in the SBA check -/
theorem ten_poison (p : Pl) (hl : p.lost = false) (hp : 10 ≤ p.poison) : loses p = true := by
  unfold loses; simp [hl, hp]

/-- 122.1f: "poisoned" = one or more poison counters -/
def poisoned (p : Pl) : Bool := decide (1 ≤ p.poison)

/-- THEOREM (122.1f): fewer than ten poison counters alone never make a player lose: with life above 0 and
no draw from an empty library, a poisoned player below ten stays in -/
theorem poisoned_stays (p : Pl) (hp : p.poison < 10) (hl : 0 < p.life) (hd : p.drewEmpty = false) (hc : p.cdm = []) :
    loses p = false := by
  unfold loses
  have h1 : decide (p.life ≤ 0) = false := by simp; omega
  have h2 : decide (10 ≤ p.poison) = false := by simp; omega
  simp [h1, h2, hd, hc]

/-- THEOREM (122.1g): a Siege with 0 defense that is not the source of a pending trigger is put away -/
theorem siege_zero_defense (g : G) (o : Perm) (hs : o.siege = true) (hd : o.defense = 0)
    (hc : o.chapterPending = false) : dies g o = true := by
  unfold dies; simp [hs, hd, hc]

/-- 122.3: the battlefield action for a surviving permanent removes
the smaller count from both kinds. -/
theorem cancel_opposite_counters (g : G) (o : CR.Gm.GO) (battlefield : CR.Gm.onBf o = true)
    (survives : dies g o.p = false) :
    (CR.Gm.act g o).map (fun result => (result.p.plus, result.p.minus)) =
      some (o.p.plus - min o.p.plus o.p.minus, o.p.minus - min o.p.plus o.p.minus) := by
  by_cases unattached : unatt g o.p = true <;>
    simp [CR.Gm.act, battlefield, survives, fixP, annihilate, unattached]

/-- 122.4: the battlefield action leaves exactly the permitted number
of capped counters when that count exceeds its limit. -/
theorem remove_counters_over_cap (g : G) (o : CR.Gm.GO) (limit : Nat)
    (battlefield : CR.Gm.onBf o = true) (survives : dies g o.p = false)
    (cap : o.p.cap = some limit) (overLimit : limit < o.p.capped) :
    (CR.Gm.act g o).map (·.p.capped) = some limit := by
  by_cases unattached : unatt g o.p = true <;>
    simp [CR.Gm.act, battlefield, survives, fixP, cap, Nat.min_eq_left (Nat.le_of_lt overLimit), unattached]

end CR.CounterSBA
