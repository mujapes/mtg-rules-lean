/-!
# GAP 233 (707.9f): conditional copy exceptions that depend on each other
707.9f: exception E applies iff the copy WITHOUT E but WITH the other exceptions has the condition.
With two mutually dependent exceptions this is a fixed-point equation that can have two solutions.
Engine decision (no ruling found): printed order, each condition sees only earlier exceptions.
Model: one characteristic (is it a creature?), exceptions = (condition, effect).
-/
namespace CR.CopyExcOrder

structure Exc where
  cond : Bool → Bool
  act  : Bool → Bool

def app (e : Exc) (on : Bool) (c : Bool) : Bool := if on then e.act c else c

/-- literal 707.9f: a choice (a1,a2) is consistent if each flag equals its condition
    on the result of applying the OTHER exception (with its flag) -/
def consistent (e1 e2 : Exc) (base : Bool) (a1 a2 : Bool) : Bool :=
  a1 == e1.cond (app e2 a2 base) && a2 == e2.cond (app e1 a1 base)

/-- printed order: e1 sees the base, e2 sees e1's result -/
def ordered (e1 e2 : Exc) (base : Bool) : Bool × Bool :=
  let a1 := e1.cond base
  (a1, e2.cond (app e1 a1 base))

/-- example: e1 "if it's a creature, it's also a creature" (keeps), e2 likewise:
    both makes-creature, each conditional on creature: both-on and both-off are consistent -/
def mk : Exc := ⟨id, fun _ => true⟩

theorem literal_ambiguous :
    consistent mk mk false true true = true ∧ consistent mk mk false false false = true := by decide

theorem ordered_unique : ordered mk mk false = (false, false) := by decide

end CR.CopyExcOrder
