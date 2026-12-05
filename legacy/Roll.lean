/-! Ignored die rolls (706.6, HOLES #232): "an ignored roll is considered to have never
happened; no abilities trigger". If triggers are checked per roll as it happens, a
later "ignore the lowest" instruction would have to un-trigger.
Perfected rule: a roll event is final only after the whole instruction (all rolls +
ignore choice); triggers see only the kept rolls.
Proved: (1) eager per-roll triggering counts the ignored roll (violates 706.6);
(2) the perfected batch rule counts exactly the kept rolls. -/

/-- roll twice, ignore the lower: kept = max -/
def kept (a b : Nat) : List Nat := [max a b]

/-- trigger: "whenever you roll a 1" — count of triggers -/
def ones (rs : List Nat) : Nat := (rs.filter (· == 1)).length

def eager (a b : Nat) : Nat := ones [a, b]
def batch (a b : Nat) : Nat := ones (kept a b)

/-- (1) eager triggers on the ignored 1 -/
theorem eager_wrong : eager 1 5 = 1 ∧ batch 1 5 = 0 := by decide

/-- (2) batch never counts more than the kept rolls show -/
theorem batch_le (a b : Nat) : batch a b ≤ 1 := by
  simp only [batch, ones, kept]
  simp [List.filter]; split <;> simp
