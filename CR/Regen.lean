/-!
# 701.19 regenerate as a destruction replacement
* 701.19a a resolving effect makes a one-use shield for this turn; 701.19b a static one never runs out
* instead of being destroyed: remove all damage, tap it, remove it from combat
* "can't be regenerated" (701.19c, 701.8c) disables shields; destroy-and-sacrifice etc. are not destroy
* shields expire at cleanup (514.2)
-/
namespace CR.Regen

structure St where
  shields : Nat        -- one-use shields this turn
  static  : Bool       -- 701.19b
  noRegen : Bool       -- "can't be regenerated"
  damage  : Nat
  tapped  : Bool
  inCombat : Bool
  onBf    : Bool

/-- 701.8a destroy, with 701.19 replacement applied -/
def destroy (s : St) : St :=
  if !s.noRegen && (s.static || s.shields > 0) then
    { s with shields := if s.static then s.shields else s.shields - 1, damage := 0, tapped := true, inCombat := false }
  else { s with onBf := false }

theorem regen_survives (s : St) (h : s.noRegen = false) (hs : s.shields > 0) : (destroy s).onBf = s.onBf := by
  simp [destroy, h, hs]

theorem regen_effects (s : St) (h : s.noRegen = false) (hs : s.shields > 0) :
    (destroy s).damage = 0 ∧ (destroy s).tapped = true ∧ (destroy s).inCombat = false := by
  simp [destroy, h, hs]

/-- each shield works once: n shields survive exactly n destructions -/
theorem shield_used (s : St) (h : s.noRegen = false) (hst : s.static = false) (hs : s.shields > 0) :
    (destroy s).shields = s.shields - 1 := by
  simp [destroy, h, hst, hs]

theorem no_regen_dies (s : St) (h : s.noRegen = true) : (destroy s).onBf = false := by
  simp [destroy, h]

theorem no_shield_dies (s : St) (hst : s.static = false) (hs : s.shields = 0) : (destroy s).onBf = false := by
  simp [destroy, hst, hs]

/-- 514.2 cleanup: one-use shields end with the turn -/
def cleanup (s : St) : St := { s with shields := 0 }
theorem cleanup_then_dies (s : St) (hst : s.static = false) : (destroy (cleanup s)).onBf = false := by
  simp [cleanup, destroy, hst]
end CR.Regen
