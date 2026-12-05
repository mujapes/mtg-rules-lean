/-! Casting order (HOLES #62). 601.2 says the casting steps are "followed in order", but
601.2b/601.4/601.5 let an early choice depend on a later one (e.g. choose a mode or
target that is only legal given how the cost will be paid).
Model: a cast = (mode m, payment p). Mode legality may look at the payment.
Proved: (1) a strictly sequential check (mode checked before payment exists, i.e.
with every payment unknown -> must hold for the default) rejects a cast that the
look-ahead rules allow; (2) perfected rule = choose the whole tuple, then validate each
step against the full tuple; it equals the sequential check whenever mode legality
ignores the payment. -/

structure Cast where
  m : Nat
  p : Nat

/-- example: mode 1 is legal only if the payment is the alternative cost (p = 1) -/
def modeOK (m p : Nat) : Bool := m == 0 || p == 1

/-- sequential: mode must be legal before payment is chosen (payment unknown = 0) -/
def seqOK (c : Cast) : Bool := modeOK c.m 0
/-- perfected: validate with the full tuple -/
def tupleOK (c : Cast) : Bool := modeOK c.m c.p

theorem seq_rejects_lookahead : seqOK ⟨1, 1⟩ = false ∧ tupleOK ⟨1, 1⟩ = true := by decide

/-- refinement: if mode legality ignores payment, both checks agree -/
theorem agree_when_independent (ok : Nat → Nat → Bool) (h : ∀ m p q, ok m p = ok m q)
    (c : Cast) : ok c.m 0 = ok c.m c.p := h c.m 0 c.p
