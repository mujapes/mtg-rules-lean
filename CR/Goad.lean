import CR.AttackTgt
/-!
# 701.15 goad as combat requirements (508.1d: obey as many requirements as possible)
Each goader g of a creature adds two requirements (701.15b,c): "attacks", and "attacks a
player other than g". Goaded is a set: the same player again adds nothing (701.15d).
`obeyed` counts what an attack choice (none = doesn't attack) satisfies.
-/
namespace CR.Goad
open CR

def goad (gs : List Nat) (p : Nat) : List Nat := if gs.contains p then gs else p :: gs

theorem goad_again (gs : List Nat) (p : Nat) : goad (goad gs p) p = goad gs p := by
  unfold goad; split <;> simp_all

def obeyed (ctl : Nat → Nat) (gs : List Nat) : Option ATgt → Nat
  | none => 0
  | some t => gs.length + (gs.filter (· != t.who ctl)).length

/-- not attacking obeys nothing; attacking anyone obeys at least the "attacks" parts -/
theorem attack_beats_stay (ctl : Nat → Nat) (gs : List Nat) (t : ATgt) (h : gs ≠ []) :
    obeyed ctl gs none < obeyed ctl gs (some t) := by
  cases gs with | nil => exact absurd rfl h | cons _ _ => simp [obeyed]; omega

/-- attacking a player who goaded none of it obeys every requirement (the maximum) -/
theorem nongoader_max (ctl : Nat → Nat) (gs : List Nat) (t u : ATgt) (h : t.who ctl ∉ gs) :
    obeyed ctl gs (some u) ≤ obeyed ctl gs (some t) := by
  have : gs.filter (· != t.who ctl) = gs := by
    apply List.filter_eq_self.mpr; intro x hx; simp; intro e; exact h (e ▸ hx)
  simp only [obeyed, this]
  have := List.length_filter_le (· != u.who ctl) gs; omega

/-- maximum possible = 2 per goader -/
theorem obeyed_le (ctl : Nat → Nat) (gs : List Nat) (o : Option ATgt) : obeyed ctl gs o ≤ 2 * gs.length := by
  cases o with
  | none => simp [obeyed]
  | some t => simp only [obeyed]; have := List.length_filter_le (· != t.who ctl) gs; omega
end CR.Goad
