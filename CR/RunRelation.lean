import CR.GameLeaveAll

/-!
# Small-step traces of the executable game

Each transition consumes one input. Finite traces have the same result as
the executable runner. A stream defines prefixes of arbitrary length without
assuming that the game will end. An infinite stream alone does not identify
a mandatory loop: input streams can also continue after the game is over.
-/

namespace CR.RunRelation
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- The graph of one executable input transition, including a refused input
or one supplied after the game stops. -/
inductive Step : FC → FIn → FC → Prop
  | input (s : FC) (i : FIn) : Step s i (lstep R ctr cpy dest tgt legal X a s i)

/-- A finite input trace. The label records exactly the inputs consumed. -/
inductive Trace : FC → List FIn → FC → Prop
  | nil (s : FC) : Trace s [] s
  | cons {s t u : FC} {i : FIn} {inputs : List FIn} :
    Step R ctr cpy dest tgt legal X a s i t →
    Trace t inputs u →
    Trace s (i :: inputs) u

theorem trace_iff_run (s t : FC) (inputs : List FIn) :
    Trace R ctr cpy dest tgt legal X a s inputs t ↔ lrun R ctr cpy dest tgt legal X a inputs s = t := by
  constructor
  · intro trace
    induction trace with
    | nil => rfl
    | cons step _ ih =>
      cases step
      exact ih
  · induction inputs generalizing s with
    | nil =>
      intro result
      change s = t at result
      subst t
      exact Trace.nil s
    | cons i inputs ih =>
      intro result
      exact Trace.cons (Step.input s i) (ih _ result)

theorem trace_keeps_invariants (s t : FC) (inputs : List FIn)
    (trace : Trace R ctr cpy dest tgt legal X a s inputs t)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    FCOK t ∧ FCPrio R.table.n t ∧ Settled t := by
  have executed := lrun_all R ctr cpy dest tgt legal X a inputs s valid priority settled
  rwa [(trace_iff_run R ctr cpy dest tgt legal X a s t inputs).mp trace] at executed

/-- The first `count` inputs of a stream, in execution order. -/
def prefixInputs (inputs : Nat → FIn) (count : Nat) : List FIn :=
  (List.range count).map inputs

/-- An execution of every finite prefix, with a compatible state sequence. -/
def StreamTrace (inputs : Nat → FIn) (states : Nat → FC) : Prop :=
  ∀ n, Step R ctr cpy dest tgt legal X a (states n) (inputs n) (states (n + 1))

def streamState (s : FC) (inputs : Nat → FIn) (n : Nat) : FC :=
  lrun R ctr cpy dest tgt legal X a (prefixInputs inputs n) s

theorem streamState_step (s : FC) (inputs : Nat → FIn) :
    StreamTrace R ctr cpy dest tgt legal X a inputs (streamState R ctr cpy dest tgt legal X a s inputs) := by
  intro n
  simpa [streamState, prefixInputs, List.range_succ, lrun, List.foldl_append] using
    (Step.input (streamState R ctr cpy dest tgt legal X a s inputs n) (inputs n))

theorem streamState_keeps_invariants (s : FC) (inputs : Nat → FIn) (n : Nat)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let state := streamState R ctr cpy dest tgt legal X a s inputs n
    FCOK state ∧ FCPrio R.table.n state ∧ Settled state :=
  lrun_all R ctr cpy dest tgt legal X a (prefixInputs inputs n) s valid priority settled

theorem streamState_stops (s : FC) (inputs : Nat → FIn) (n : Nat)
    (over : gameOver R.table.n s = true) :
    streamState R ctr cpy dest tgt legal X a s inputs n = s :=
  lrun_over R ctr cpy dest tgt legal X a (prefixInputs inputs n) s over

end CR.RunRelation
