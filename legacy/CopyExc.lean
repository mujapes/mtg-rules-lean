/-! Copy exceptions (707.9f, HOLES #233): an exception's condition is checked on the
copy "without that exception but with the other exceptions" — circular when
exceptions feed each other. Example: A = "it's a creature" (unconditional),
B = "if it's a creature, it gets +1/+1 counter-ability X".
Proved: the per-exception hypothetical is well defined here, but evaluating in
the two printed orders with "each sees only earlier ones" gives different results,
so the perfected rule must pick one: all-others semantics (707.9f literal) agrees
with order [A, B]. -/

structure Cp where
  creature : Bool
  x : Bool
deriving DecidableEq

def excA (c : Cp) : Cp := { c with creature := true }
def excB (c : Cp) : Cp := if c.creature then { c with x := true } else c

def seq : List (Cp → Cp) → Cp → Cp
  | [], c => c
  | f :: fs, c => seq fs (f c)

def base : Cp := ⟨false, false⟩

theorem orders_differ : seq [excA, excB] base ≠ seq [excB, excA] base := by decide

/-- 707.9f literal for B: check B's condition on base + A (all other exceptions) -/
def literalB : Bool := (excA base).creature

theorem literal_matches_AB : literalB = true ∧ (seq [excA, excB] base).x = true := by decide
