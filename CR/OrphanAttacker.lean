/-!
# GAP 57 (506.4c vs 509.1a): attacker whose planeswalker/battle left combat — blockable? by whom?
Rulings: "If a creature attacks a planeswalker and that planeswalker leaves the battlefield, the
creature continues to attack. If it's blocked, it'll deal combat damage as normal" -> blockable.
Engine: each attacker stores `defender` (the player it attacked, 508.5) set at declaration;
509.1a blockability is checked against that stored player, not the current attack target.
-/
namespace CR.OrphanAttacker

structure Attacker where
  target : Option Nat    -- planeswalker/battle/player object; none after removal
  defender : Nat         -- 508.5 defending player, fixed at declaration

def canBlock (a : Attacker) (p : Nat) : Bool := a.defender == p

def unblockedDamage (a : Attacker) (n : Nat) : Nat := if a.target.isSome then n else 0

theorem orphan_blockable (d : Nat) : canBlock ⟨none, d⟩ d = true := by simp [canBlock]
theorem orphan_no_damage (d n : Nat) : unblockedDamage ⟨none, d⟩ n = 0 := rfl

end CR.OrphanAttacker
