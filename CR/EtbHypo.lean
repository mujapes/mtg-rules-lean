/-!
# GAP 79 (613.2a): "as enters" choices are copiable only if they set P/T (literal flag).
# GAP 80 (613.10/11): object layers, then player effects, then rule effects; no cross-group
dependency (613.8 is per layer) — strict group order.
# GAP 81 (614.12): ETB replacements judged on the hypothetical permanent incl. replacements
already applied. Engine: 616 loop; after each applied replacement recompute the hypothetical
characteristics and the applicable set. Each applied replacement is removed from the pool (614.5: applies once); fuel_bound only bounds steps.
-/
namespace CR.EtbHypo

structure Rep where
  id : Nat
  needsCreature : Bool
  makesCreature : Bool

/-- one pass of the loop: pick the first applicable, unused replacement -/
def step (creature : Bool) (pool : List Rep) : Option Rep :=
  pool.find? (fun r => !r.needsCreature || creature)

def run : Nat → Bool → List Rep → List Nat
  | 0, _, _ => []
  | n+1, c, pool =>
    match step c pool with
    | none => []
    | some r => r.id :: run n (c || r.makesCreature) (pool.filter (·.id != r.id))

/-- A makes it a creature, which enables B (creature-only) -/
theorem enables : run 5 false [⟨2, true, false⟩, ⟨1, false, true⟩] = [1, 2] := rfl

theorem fuel_bound (n : Nat) (c : Bool) (p : List Rep) : (run n c p).length ≤ n := by
  induction n generalizing c p with
  | zero => simp [run]
  | succ k ih => simp only [run]; split <;> simp [ih]

end CR.EtbHypo
