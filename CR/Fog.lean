import CR.ShieldMatch
import CR.ShieldLife
/-!
# "Prevent all combat damage that would be dealt this turn" from the general pieces
= one eot shield (ShieldLife.Dur.eot) watching any recipient, any source, combat only,
whose amount is unbounded: modelled as `static n` with n ≥ every event's damage. "All" needs no
new rule: it is the static shield at any bound covering the event.
-/
namespace CR.Fog
open CR.Prev CR.ShieldMatch

def fog (n : Nat) : W := { rcp := none, src := none, combatOnly := true, sh := .static n }

theorem stops_combat (e : Ev) (n : Nat) (hc : e.combat = true) (hn : e.n ≤ n) :
    (step false e [fog n]).1 = 0 := by
  simp [step, sees, fog, hc, CR.Shields.run, apply]; omega

theorem lets_noncombat (e : Ev) (n : Nat) (hc : e.combat = false) : (step false e [fog n]).1 = e.n :=
  none_sees false e _ (by intro w hw; simp at hw; subst hw; simp [sees, fog, hc])

theorem unprev_through (e : Ev) (n : Nat) : (step true e [fog n]).1 = e.n := by
  simp [step, CR.Shields.unprev]
end CR.Fog
