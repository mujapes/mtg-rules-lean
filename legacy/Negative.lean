/-! Negative values in calculations (HOLES #20). 107.1b: a negative result is treated as 0
"unless that effect doubles, triples, or sets" life or P/T. The list is closed.
Proved: under the literal list, "quadruple" a power of -2 gives 0 (clamped input),
while "double, then double" gives -8 — the same multiplication by 4 gets two answers.
Perfected: the exception covers every multiplication by a positive integer (and sets);
then quadruple = double∘double. -/

def clamp (x : Int) : Int := if x < 0 then 0 else x

def dbl (x : Int) : Int := 2 * x            -- listed: no clamp
def quadLit (x : Int) : Int := 4 * clamp x  -- not listed: clamped
def mulP (k : Nat) (x : Int) : Int := k * x -- perfected: any positive multiple

theorem literal_breaks : quadLit (-2) ≠ dbl (dbl (-2)) := by decide

theorem perfected_composes (x : Int) : mulP 4 x = dbl (dbl x) := by
  simp [mulP, dbl]; omega
