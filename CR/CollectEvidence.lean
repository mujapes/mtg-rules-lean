/-!
# GAP 129 (701.59a-b): collect evidence N = exile any cards from your graveyard with total
mana value N or greater. Feasibility looks like subset-sum, but mana values are naturals, so a
qualifying subset exists iff the whole graveyard sums to ≥ N (monotone: adding cards never lowers
the sum). The engine checks the total; choosing WHICH cards stays a player choice.
-/
namespace CR.CollectEvidence

def total (gy : List Nat) : Nat := gy.foldr (· + ·) 0

/-- a chosen exile set is legal iff it is a sublist of the graveyard with total ≥ n -/
def legalChoice (gy pick : List Nat) (n : Nat) : Prop := pick.Sublist gy ∧ n ≤ total pick

def feasible (gy : List Nat) (n : Nat) : Bool := decide (n ≤ total gy)

theorem total_sublist_le : ∀ {a b : List Nat}, a.Sublist b → total a ≤ total b
  | _, _, .slnil => Nat.le_refl _
  | _, _, .cons x h => by have := total_sublist_le h; simp [total] at *; omega
  | _, _, .cons₂ x h => by have := total_sublist_le h; simp [total] at *; omega

/-- general rule: some legal choice exists iff the total check passes -/
theorem feasible_iff (gy : List Nat) (n : Nat) :
    (∃ pick, legalChoice gy pick n) ↔ feasible gy n = true := by
  constructor
  · rintro ⟨p, hs, hn⟩
    simp [feasible]; exact Nat.le_trans hn (total_sublist_le hs)
  · intro h
    exact ⟨gy, List.Sublist.refl _, by simpa [feasible] using h⟩

example : feasible [1, 2, 3] 6 = true := rfl
example : feasible [1, 2, 2] 6 = false := rfl

end CR.CollectEvidence
