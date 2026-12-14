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

/-- A certificate for the mandatory-loop draw rule. The supplied legality
and mandatory predicates classify the game's actual choices. The certificate
proves progress and closure on every legal continuation in the loop region. -/
structure MandatoryLoop (allowed mandatory : FC → FIn → Prop)
    (unlimited : FC → Prop) (initial : FC) : Type where
  region : FC → Prop
  starts : region initial
  ongoing : ∀ s, region s → gameOver R.table.n s = false
  fullRange : ∀ s, region s → unlimited s
  progresses : ∀ s, region s → ∃ i, allowed s i ∧ lstep R ctr cpy dest tgt legal X a s i ≠ s
  onlyMandatory : ∀ s i, region s → allowed s i → mandatory s i
  closed : ∀ s i, region s → allowed s i → region (lstep R ctr cpy dest tgt legal X a s i)
  period : Nat
  positivePeriod : 0 < period
  phase : FC → Nat
  phaseBound : ∀ s, region s → phase s < period
  eventsAt : Nat → List Event
  visibleCycle : ∃ i < period, eventsAt i ≠ []
  advances : ∀ s i, region s → allowed s i →
    phase (lstep R ctr cpy dest tgt legal X a s i) = (phase s + 1) % period
  repeatsEvents : ∀ s i, region s → allowed s i →
    let next := lstep R ctr cpy dest tgt legal X a s i
    next.cc.c.ps.s.g.evs = s.cc.c.ps.s.g.evs ++ eventsAt (phase s)

/-- Every legal stream prefix stays in the certified region. A progress
certificate is additional evidence, separate from running any finite prefix. -/
theorem mandatoryLoop_prefix (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (loop : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s)
    (inputs : Nat → FIn)
    (legalInputs : ∀ n, allowed (streamState R ctr cpy dest tgt legal X a s inputs n) (inputs n)) :
    ∀ n, loop.region (streamState R ctr cpy dest tgt legal X a s inputs n) := by
  intro n
  induction n with
  | zero => exact loop.starts
  | succ n ih =>
    have step : streamState R ctr cpy dest tgt legal X a s inputs (n + 1) =
        lstep R ctr cpy dest tgt legal X a (streamState R ctr cpy dest tgt legal X a s inputs n) (inputs n) := by
      simp [streamState, prefixInputs, List.range_succ, lrun, List.foldl_append]
    rw [step]
    exact loop.closed _ _ ih (legalInputs n)

theorem mandatoryLoop_period (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (loop : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s)
    (inputs : Nat → FIn)
    (legalInputs : ∀ n, allowed (streamState R ctr cpy dest tgt legal X a s inputs n) (inputs n))
    (n : Nat) :
    let state := streamState R ctr cpy dest tgt legal X a s inputs
    (state (n + loop.period + 1)).cc.c.ps.s.g.evs.drop
      (state (n + loop.period)).cc.c.ps.s.g.evs.length =
    (state (n + 1)).cc.c.ps.s.g.evs.drop (state n).cc.c.ps.s.g.evs.length := by
  let state := streamState R ctr cpy dest tgt legal X a s inputs
  have inside := mandatoryLoop_prefix R ctr cpy dest tgt legal X a allowed mandatory unlimited s loop inputs legalInputs
  have step (k : Nat) : state (k + 1) = lstep R ctr cpy dest tgt legal X a (state k) (inputs k) := by
    simp [state, streamState, prefixInputs, List.range_succ, lrun, List.foldl_append]
  have phase (k : Nat) : loop.phase (state k) = (loop.phase s + k) % loop.period := by
    induction k with
    | zero =>
      change loop.phase s = (loop.phase s + 0) % loop.period
      simp [Nat.mod_eq_of_lt (loop.phaseBound _ loop.starts)]
    | succ k ih =>
      rw [step, loop.advances _ _ (inside k) (legalInputs k), ih,
        Nat.mod_add_mod, Nat.add_assoc]
  have suffix (k : Nat) :
      (state (k + 1)).cc.c.ps.s.g.evs.drop (state k).cc.c.ps.s.g.evs.length =
        loop.eventsAt (loop.phase (state k)) := by
    rw [step, loop.repeatsEvents _ _ (inside k) (legalInputs k)]
    exact List.drop_left
  change (state (n + loop.period + 1)).cc.c.ps.s.g.evs.drop
      (state (n + loop.period)).cc.c.ps.s.g.evs.length =
    (state (n + 1)).cc.c.ps.s.g.evs.drop (state n).cc.c.ps.s.g.evs.length
  rw [suffix, suffix, phase, phase, ← Nat.add_assoc, Nat.add_mod_right]

/-- 104.4b / 733.4: record a global draw from a mandatory-loop certificate.
The executor does not infer this certificate from its announcement cutoff. -/
def recordMandatoryDraw (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (_certificate : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s) : FC :=
  { s with cc.c := setGame (EffWinLose.drawE.run s.cc.c.ps.s.g) s.cc.c }

theorem mandatoryDraw_stops (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (certificate : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s) :
    gameOver R.table.n (recordMandatoryDraw R ctr cpy dest tgt legal X a allowed mandatory unlimited s certificate) = true := by
  simp [gameOver, recordMandatoryDraw, setGame, EffWinLose.globalDraw_recorded]

theorem mandatoryDraw_freezes_run (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (certificate : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s)
    (inputs : List FIn) :
    let drawn := recordMandatoryDraw R ctr cpy dest tgt legal X a allowed mandatory unlimited s certificate
    lrun R ctr cpy dest tgt legal X a inputs drawn = drawn :=
  lrun_over R ctr cpy dest tgt legal X a inputs _
    (mandatoryDraw_stops R ctr cpy dest tgt legal X a allowed mandatory unlimited s certificate)

theorem mandatoryDraw_keeps_invariants (allowed mandatory : FC → FIn → Prop) (unlimited : FC → Prop)
    (s : FC) (certificate : MandatoryLoop R ctr cpy dest tgt legal X a allowed mandatory unlimited s)
    (valid : FCOK s) (priority : FCPrio R.table.n s) :
    let drawn := recordMandatoryDraw R ctr cpy dest tgt legal X a allowed mandatory unlimited s certificate
    FCOK drawn ∧ FCPrio R.table.n drawn := by
  let g := EffWinLose.drawE.run s.cc.c.ps.s.g
  have ids : g.objs.map (fun o => (o.p.id, o.zone)) = s.cc.c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) := rfl
  have inv := setGame_inv g s.cc.c valid.1 ids rfl rfl
  have slots := v6_of_back s.cc.c.ps.s (setGame g s.cc.c).ps.s
    (keeps_of_map _ _ ids.symm) (fun _ mem _ => mem) valid.2.1
  exact ⟨⟨inv, slots, valid.2.2⟩, priority⟩

end CR.RunRelation
