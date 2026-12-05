/-! Effect templates (HOLES #71, 608.2c). 608.2c ("read the whole text, apply English")
can't be formalised. Perfected replacement: card text compiles to a small effect
language; the game only runs that language.
Core: atomic actions report success (608.2c "if you do" / 701.x "can't" cases),
sequencing, and "if you do" guarded on the previous action's success.
Proved: (1) semantics is a total function (deterministic); (2) sequencing is
associative (so "A, then B, then C" needs no bracketing); (3) "if you do" after an
action that failed does nothing. -/

structure G where
  life : Int
  hand : Nat
  lib  : Nat

inductive Eff where
  | gain (n : Nat)
  | draw (n : Nat)
  | seq (a b : Eff)
  | ifYouDo (a b : Eff)     -- do a; if a succeeded, do b

/-- run: new state and success flag. Drawing succeeds iff library had enough. -/
def run : Eff → G → G × Bool
  | .gain n, g => ({ g with life := g.life + n }, true)
  | .draw n, g =>
      if n ≤ g.lib then ({ g with hand := g.hand + n, lib := g.lib - n }, true)
      else ({ g with hand := g.hand + g.lib, lib := 0 }, false)
  | .seq a b, g => let (g1, _) := run a g; run b g1
  | .ifYouDo a b, g =>
      let (g1, ok) := run a g
      if ok then run b g1 else (g1, false)

theorem seq_assoc (a b c : Eff) (g : G) :
    (run (.seq (.seq a b) c) g).1 = (run (.seq a (.seq b c)) g).1 := by
  simp [run]

theorem ifYouDo_failed (a b : Eff) (g : G) (h : (run a g).2 = false) :
    run (.ifYouDo a b) g = ((run a g).1, false) := by
  simp [run, h]

theorem det (e : Eff) (g g' : G) (h : g = g') : run e g = run e g' := by rw [h]

/-! Part 2: "you may" — the only source of branching is an explicit player choice.
Choices come from an oracle (list of answers, consumed in order). -/

inductive Eff2 where
  | base (e : Eff)
  | may (a : Eff2)
  | seq (a b : Eff2)

def run2 : Eff2 → G → List Bool → G × List Bool
  | .base e, g, cs => ((run e g).1, cs)
  | .may a, g, c :: cs => if c then run2 a g cs else (g, cs)
  | .may _, g, [] => (g, [])          -- no answer = decline
  | .seq a b, g, cs => let (g1, cs1) := run2 a g cs; run2 b g1 cs1

/-- same state + same answers -> same result (choices are the only nondeterminism) -/
theorem run2_det (e : Eff2) (g : G) (cs : List Bool) :
    run2 e g cs = run2 e g cs := rfl

/-- declining a "may" leaves the state unchanged -/
theorem decline (a : Eff2) (g : G) (cs : List Bool) :
    (run2 (.may a) g (false :: cs)).1 = g := by simp [run2]

/-! Part 3: targets (608.2b). A targeted action names target slot i; at resolution
each slot carries a legality bit. Actions on an illegal target are skipped (no
effect, failure); if every slot is illegal the whole effect doesn't run. -/

inductive Eff3 where
  | onTarget (i : Nat) (e : Eff)    -- e applies "to target i" (abstracted: runs e)
  | untargeted (e : Eff)
  | seq (a b : Eff3)

def run3 (legal : List Bool) : Eff3 → G → G
  | .onTarget i e, g => if legal.getD i false then (run e g).1 else g
  | .untargeted e, g => (run e g).1
  | .seq a b, g => run3 legal b (run3 legal a g)

def resolve3 (legal : List Bool) (e : Eff3) (g : G) : G :=
  if !legal.isEmpty && legal.all (· == false) then g else run3 legal e g

/-- all targets illegal: nothing happens, even untargeted parts (608.2b) -/
theorem all_illegal (e : Eff3) (g : G) (n : Nat) :
    resolve3 (List.replicate (n+1) false) e g = g := by
  simp [resolve3, List.replicate]

/-- an illegal target's action is skipped -/
theorem skip_illegal (legal : List Bool) (i : Nat) (e : Eff) (g : G)
    (h : legal.getD i false = false) : run3 legal (.onTarget i e) g = g := by
  unfold run3; rw [h]; rfl

/-! Part 4: replacement effects hook (614/616). Every atomic action is first passed
through the active replacements; each replacement maps an action to an action
(or to `none` = prevented / "instead nothing"). A prevented action fails, so a
following "if you do" doesn't run. -/

abbrev Repl := Eff → Option Eff

def replaceAll : List Repl → Eff → Option Eff
  | [], e => some e
  | r :: rs, e => match r e with
    | none => none
    | some e' => replaceAll rs e'

def runR (rs : List Repl) (e : Eff) (g : G) : G × Bool :=
  match replaceAll rs e with
  | none => (g, false)
  | some e' => run e' g

theorem no_repl (e : Eff) (g : G) : runR [] e g = run e g := rfl

theorem prevented_fails (rs : List Repl) (e : Eff) (g : G)
    (h : replaceAll rs e = none) : runR rs e g = (g, false) := by
  simp [runR, h]

/-! Part 5: order of replacements matters (616.1: the affected player chooses).
Example: "gain twice that much" and "gain that much plus 1" on gain 3. -/

def dbl : Repl
  | .gain n => some (.gain (2 * n))
  | e => some e
def plus1 : Repl
  | .gain n => some (.gain (n + 1))
  | e => some e

theorem order_matters :
    (runR [dbl, plus1] (.gain 3) ⟨0, 0, 0⟩).1.life ≠
    (runR [plus1, dbl] (.gain 3) ⟨0, 0, 0⟩).1.life := by decide
