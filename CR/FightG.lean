import CR.DmgResult
import CR.Fight
/-!
# 701.14 fight on the game: both damage events read the creatures from the state BEFORE
the fight (simultaneous, 120 + LKI), through the full 120.3 results table (deathtouch,
lifelink, infect, wither all apply). Non-combat damage.
-/
namespace CR.Gm
open CR

def fightG (ctlOf : Nat → Nat) (tox : Nat → Nat) (kind : Nat → Kind) (g : Game) (a b : Nat) : Game :=
  match permOf g a, permOf g b with
  | some pa, some pb =>
    dealDmg pb (ctlOf b) (tox b) false kind (dealDmg pa (ctlOf a) (tox a) false kind g (.obj b) pa.power) (.obj a) pb.power
  | _, _ => g

/-- 701.14b: a creature gone from the battlefield => no damage at all -/
theorem fightG_gone (ctlOf tox kind) (g : Game) (a b : Nat) (h : permOf g a = none ∨ permOf g b = none) :
    fightG ctlOf tox kind g a b = g := by
  unfold fightG; rcases h with h | h <;> simp [h] <;> split <;> simp_all

/-- two 0-power creatures fight: nothing happens -/
theorem fightG_zero (ctlOf tox kind) (g : Game) (a b : Nat) (pa pb : SB.Perm) (ha : permOf g a = some pa)
    (hb : permOf g b = some pb) (h0 : pa.power = 0) (h1 : pb.power = 0) : fightG ctlOf tox kind g a b = g := by
  simp [fightG, ha, hb, h0, h1, dealDmg_zero]
end CR.Gm
