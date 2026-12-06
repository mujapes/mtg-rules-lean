/-!
# GAP 100 (701.15): goad = set of (goader, expiry) on the creature; each entry adds an attack
requirement ("attack a player other than goader if able"); entries expire at goader's next turn.
# GAP 101 (701.17d): "the milled card" after a replacement made it several -> each (map).
# GAP 102 (701.19): regeneration shield = one-shot replacement, expires end of turn;
"can't be regenerated" makes shields do nothing (they still exist and can be created).
-/
namespace CR.GoadRegen

structure Goad where
  goader : Nat
  expiresOnTurnOf : Nat

def active (gs : List Goad) (turnStartOf : Nat) : List Goad :=
  gs.filter (·.expiresOnTurnOf != turnStartOf)

theorem expires (g : Nat) : active [⟨g, g⟩] g = [] := by simp [active]
theorem two_goaders_two_reqs : (active [⟨1, 1⟩, ⟨2, 2⟩] 3).length = 2 := rfl

structure Regen where
  shields : Nat
  cantRegen : Bool

/-- destruction: returns (destroyed?, state after) -/
def destroy (r : Regen) : Bool × Regen :=
  if r.shields > 0 && !r.cantRegen then (false, { r with shields := r.shields - 1 })
  else (true, r)

theorem shield_used : destroy ⟨1, false⟩ = (false, ⟨0, false⟩) := rfl
theorem cant_regen_dies : (destroy ⟨3, true⟩).1 = true := rfl

end CR.GoadRegen
