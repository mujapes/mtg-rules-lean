import CR.SBAP3
/-!
# 103.4, 119.1, 119.1c: starting life totals, read by the loop's SBA check (R36)

* 103.4 / 119.1 "Each player begins the game with a starting life total of 20. Some variant games have
  different starting life totals."
* 119.1c "In a Commander game, each player's starting life total is 40."
The loop has no fixed start constructor (a game is started from any valid state); `startPl life` is the
player record a game starts with: that life total, no poison counters, no draw attempted from an empty
library, not lost (SB.Pl). Two-Headed Giant's team life (103.4a/119.1a) needs teams, which the loop does
not have (GAPS 343); Vanguard (119.1b) is CR/Vanguard.vgLife.
-/
namespace CR.StartLife
open CR CR.SB

/-- the player record at the start of a game with starting life `life` -/
def startPl (life : Int) : Pl := { life := life, poison := 0, drewEmpty := false, lost := false }

/-- 103.4/119.1: the normal starting life total; 119.1c: Commander's -/
def normalLife : Int := 20
def commanderLife : Int := 40

/-- THEOREM (103.4/119.1): every player of a normal game starts with 20 life -/
theorem normal_start (n : Nat) : ∀ p ∈ List.replicate n (startPl normalLife), p.life = 20 := by
  intro p hp; rw [List.eq_of_mem_replicate hp]; rfl

/-- THEOREM (103.4 with 104.3b/704.5): no player loses in the first SBA check of a game started with a
positive starting life total (20, 40, ...): the check does not end the game at its start -/
theorem start_no_loss (life : Int) (h : 0 < life) : loses (startPl life) = false := by
  unfold loses startPl
  have : decide (life ≤ 0) = false := by simp; omega
  simp [this]

/-- THEOREM (119.1c): a Commander game's players start with 40 life, and none of them loses at once -/
theorem commander_start (n : Nat) :
    (∀ p ∈ List.replicate n (startPl commanderLife), p.life = 40) ∧ loses (startPl commanderLife) = false :=
  ⟨fun p hp => by rw [List.eq_of_mem_replicate hp]; rfl, start_no_loss _ (by decide)⟩

/-- THEOREM (119.1 + 704.5a): a start state whose players all start alive with positive life makes the
SBA check find no player to lose -/
theorem no_player_loses (life : Int) (h : 0 < life) (n : Nat) :
    (List.replicate n (startPl life)).any loses = false := by
  simp [List.any_eq_false, start_no_loss life h]

end CR.StartLife
