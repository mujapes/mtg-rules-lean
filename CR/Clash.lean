/-!
# 701.30 clash
Each clashing player reveals their top card; a player wins if their card's mana value is
higher than every other revealed card (701.30c); a player with an empty library reveals
nothing (MV counts as none, can't win). Then each puts their card on top or bottom.
-/
namespace CR.Clash

/-- top card mana value, none for an empty library -/
def top (mv : Nat → Nat) (lib : List Nat) : Option Nat := lib.head?.map mv

def wins (me : Option Nat) (others : List (Option Nat)) : Bool :=
  match me with
  | none => false
  | some m => others.all fun o => match o with | none => true | some x => x < m

theorem empty_loses (others : List (Option Nat)) : wins none others = false := rfl

/-- equal mana values: neither wins -/
theorem tie_no_win (m : Nat) : wins (some m) [some m] = false := by simp [wins]

/-- at most one of two players wins -/
theorem not_both (a b : Option Nat) : ¬ (wins a [b] = true ∧ wins b [a] = true) := by
  cases a <;> cases b <;> simp [wins] <;> omega

/-- against an empty library any revealed card wins -/
theorem beats_empty (m : Nat) : wins (some m) [none] = true := rfl
end CR.Clash
