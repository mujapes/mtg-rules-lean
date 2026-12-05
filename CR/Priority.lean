/-!
# CR 117 — Timing and priority (rules-first rebuild, 12-05)

The game is a loop of priority windows (117). This file models the window machine
itself, independent of any card: what an object on the stack *does* is a parameter
(`resolve`), constrained only by what 608 says resolution must do to the stack
(the top object leaves it). Every theorem here is quantified over all states.

Rules covered:
* 117.3a  the active player receives priority at the start of most steps
* 117.3b  after a spell/ability resolves, the active player receives priority
* 117.3c  a player who casts/activates receives priority afterwards
* 117.3d  a player who passes gives priority to the next player in turn order
* 117.4   all players pass in succession: top of stack resolves; empty stack: step ends
-/

namespace CR

/-- Players are seats `0 .. n-1`, turn order = seat order (101.4 APNAP starts at the active player). -/
structure Table where
  n : Nat
  hn : 0 < n

/-- The window state. `stack` holds object ids (top = head, 405.2). `passes` counts
consecutive passes since the last action or resolution (117.4 "in succession"). -/
structure Win (α : Type) where
  active   : Nat          -- active player (seat)
  holder   : Nat          -- player with priority
  stack    : List α
  passes   : Nat
  stepDone : Bool         -- the step/phase has ended (117.4, 500.2)

variable {α : Type}

/-- 117.3d: next player in turn order. -/
def next (t : Table) (p : Nat) : Nat := (p + 1) % t.n

/-- 117.4 + 608: one player passes. If this completes a full round of passes, the top
object resolves (via `resolve`, which must remove it) and the active player gets
priority (117.3b); on an empty stack the step ends instead. -/
def pass (t : Table) (resolve : List α → List α) (w : Win α) : Win α :=
  if w.passes + 1 < t.n then
    { w with holder := next t w.holder, passes := w.passes + 1 }
  else match w.stack with
    | [] => { w with passes := 0, stepDone := true }
    | s  => { w with stack := resolve s, holder := w.active, passes := 0 }

/-- 117.3c: putting an object on the stack (casting/activating); same player keeps priority. -/
def act (w : Win α) (x : α) : Win α :=
  { w with stack := x :: w.stack, passes := 0 }

/-- 608 contract on `resolve`: resolution removes exactly the top object; anything it
puts on the stack (copies, triggers) is accounted separately by `added`. -/
def Pops (resolve : List α → List α) : Prop :=
  ∀ x rest, ∃ added : List α, resolve (x :: rest) = added ++ rest

/-! ## Theorems (all states) -/

/-- 117.3d: a pass that is not the last in the round hands priority to the next player. -/
theorem pass_rotates (t : Table) (r : List α → List α) (w : Win α) (h : w.passes + 1 < t.n) :
    (pass t r w).holder = next t w.holder ∧ (pass t r w).stack = w.stack := by
  simp [pass, h]

/-- 117.3c: acting never moves priority and restarts the round of passes. -/
theorem act_keeps (w : Win α) (x : α) :
    (act w x).holder = w.holder ∧ (act w x).passes = 0 ∧ (act w x).stack = x :: w.stack := by
  simp [act]

/-- 117.4 + 117.3b: the pass that completes the round, with a nonempty stack, resolves
the top object and gives priority to the active player; the step does not end. -/
theorem round_resolves (t : Table) (r : List α → List α) (w : Win α) (x : α) (rest : List α)
    (hs : w.stack = x :: rest) (h : ¬ w.passes + 1 < t.n) :
    (pass t r w).stack = r (x :: rest) ∧ (pass t r w).holder = w.active ∧
    (pass t r w).passes = 0 ∧ (pass t r w).stepDone = w.stepDone := by
  simp [pass, h, hs]

/-- 117.4: the round completing on an empty stack ends the step and changes nothing else. -/
theorem round_ends_step (t : Table) (r : List α → List α) (w : Win α)
    (hs : w.stack = []) (h : ¬ w.passes + 1 < t.n) :
    (pass t r w).stepDone = true ∧ (pass t r w).stack = [] := by
  simp [pass, h, hs]

/-- A pass never ends the step while something is on the stack (117.4: the step ends
only when all players pass in succession with an empty stack). -/
theorem no_end_with_stack (t : Table) (r : List α → List α) (w : Win α) (x : α) (rest : List α)
    (hs : w.stack = x :: rest) (hd : w.stepDone = false) :
    (pass t r w).stepDone = false := by
  unfold pass
  split
  · simpa using hd
  · simp [hs, hd]

/-- 117.4 + 608 contract: with a resolution that adds nothing, a full round of passes
shrinks the stack by exactly one — the game makes progress. -/
theorem round_progress (t : Table) (r : List α → List α) (hr : ∀ x rest, r (x :: rest) = rest)
    (w : Win α) (x : α) (rest : List α) (hs : w.stack = x :: rest) (h : ¬ w.passes + 1 < t.n) :
    (pass t r w).stack.length + 1 = w.stack.length := by
  simp [pass, h, hs, hr]

/-- passes stay below the number of players (the counter never overflows a round). -/
theorem passes_bounded (t : Table) (r : List α → List α) (w : Win α) (_hw : w.passes < t.n) :
    (pass t r w).passes < t.n := by
  unfold pass
  split
  · simpa using ‹w.passes + 1 < t.n›
  · split <;> simp [t.hn]

end CR
