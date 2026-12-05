import CR.LibOps
/-!
# 729 rad counters: "At the beginning of each player's precombat main phase, if that player has
one or more rad counters, they mill cards equal to the number of rad counters they have. For each
nonland card milled this way, they lose 1 life and a rad counter."
Mill = LibOps.mill (701.17).
-/
namespace CR.Rad

/-- (life lost, rad counters left) -/
def rad (isLand : Nat → Bool) (lib : List Nat) (r : Nat) : Nat × Nat :=
  let milled := (CR.Lib.mill lib r).2
  let k := (milled.filter (!isLand ·)).length
  (k, r - k)

theorem loss_le (isLand : Nat → Bool) (lib : List Nat) (r : Nat) : (rad isLand lib r).1 ≤ r := by
  simp only [rad]
  have h1 := List.length_filter_le (fun x => !isLand x) (CR.Lib.mill lib r).2
  have h2 := CR.Lib.mill_count lib r
  omega

/-- life lost + counters left = counters before (each nonland trades one for one) -/
theorem conserve (isLand : Nat → Bool) (lib : List Nat) (r : Nat) : (rad isLand lib r).1 + (rad isLand lib r).2 = r := by
  have := loss_le isLand lib r; simp only [rad] at *; omega

theorem no_rad (isLand : Nat → Bool) (lib : List Nat) : rad isLand lib 0 = (0, 0) := by
  simp [rad, CR.Lib.mill, CR.Lib.look]

/-- empty library: nothing milled, nothing lost, counters stay -/
theorem empty_lib (isLand : Nat → Bool) (r : Nat) : rad isLand [] r = (0, r) := by
  simp [rad, CR.Lib.mill, CR.Lib.look]
end CR.Rad
