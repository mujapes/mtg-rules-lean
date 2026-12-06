/-!
# GAP 68 (113.5/209.2/306.5d/606.3): loyalty timing stated four times — one rule (606.3)
Once per turn per PERMANENT, counted on the permanent (any player's activation counts),
sorcery timing. A new object (zone change) has a fresh count.
# GAP 69 (605.1a/b): "could add mana" = static classification of the ability's text at load
(an effect that adds mana, no target, not a loyalty ability), independent of the game state.
# GAP 67: text format, n/a.
-/
namespace CR.LoyaltyOnce

structure Perm where
  activatedThisTurn : Nat

def canActivate (p : Perm) (sorceryTiming : Bool) : Bool := p.activatedThisTurn == 0 && sorceryTiming

def activate (p : Perm) : Perm := ⟨p.activatedThisTurn + 1⟩

theorem second_blocked (p : Perm) (s : Bool) : canActivate (activate p) s = false := by
  simp [canActivate, activate]

/-- zone change -> new object -> fresh count -/
def newObject : Perm := ⟨0⟩
theorem fresh_after_blink : canActivate newObject true = true := rfl

structure AbilText where
  addsMana : Bool
  targets : Bool
  loyalty : Bool

def isManaAbility (a : AbilText) : Bool := a.addsMana && !a.targets && !a.loyalty

theorem targeted_not_mana : isManaAbility ⟨true, true, false⟩ = false := rfl

end CR.LoyaltyOnce
