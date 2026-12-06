/-!
# GAP 209 (702.102c-d, 608.2b): a fused split spell has both halves' costs added, both halves'
targets, resolves left instructions then right. It is removed for illegal targets only if ALL
its targets are illegal; otherwise a half whose own targets are all illegal does nothing.
-/
namespace CR.Fuse

structure Half where
  cost : Nat
  targets : List Nat
  fx : List String

def fusedCost (l r : Half) : Nat := l.cost + r.cost
def allTargets (l r : Half) : List Nat := l.targets ++ r.targets

def halfRuns (legal : Nat → Bool) (h : Half) : Bool := h.targets.isEmpty || h.targets.any legal

def resolve (legal : Nat → Bool) (l r : Half) : Option (List String) :=
  if (allTargets l r).isEmpty || (allTargets l r).any legal then
    some ((if halfRuns legal l then l.fx else []) ++ (if halfRuns legal r then r.fx else []))
  else none

theorem fused_cost_add (l r : Half) : fusedCost l r = l.cost + r.cost := rfl

theorem fizzle_iff_all_illegal (legal) (l r : Half) (hne : allTargets l r ≠ []) :
    resolve legal l r = none ↔ (allTargets l r).all (fun t => !legal t) = true := by
  have : (allTargets l r).isEmpty = false := by cases h : allTargets l r <;> simp_all
  simp [resolve, this, List.all_eq_true, List.any_eq_true]

theorem left_first (legal) (l r : Half) (hl : halfRuns legal l = true) (hr : halfRuns legal r = true)
    (h : (allTargets l r).isEmpty = true ∨ (allTargets l r).any legal = true) :
    resolve legal l r = some (l.fx ++ r.fx) := by
  rcases h with h | h <;> simp [resolve, h, hl, hr]

end CR.Fuse
