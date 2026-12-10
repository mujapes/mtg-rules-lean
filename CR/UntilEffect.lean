/-!
# 610.3 / 610.4 one-shot effects "until" an event

"Exile X until Y leaves the battlefield", "X phases out until ...": a first one-shot effect moves
the object (or phases it out); immediately after the specified event a second one-shot effect
returns it (phases it in).

* 610.3a/b, 610.4b/c  the event already occurred after the spell or ability went on the stack
         (triggered: after it triggered) and before the first effect would occur: nothing moves.
         (So the object can never be left away for good by removing the source in response.)
* 610.3   the return happens immediately after the event.
* 610.3c  returned to the battlefield under its OWNER's control unless stated otherwise.
* 610.3d / 610.4d  returns created by simultaneous events are simultaneous.
* 610.4a  a permanent phased out "until" does not phase in during the untap step; if another
         effect phases it in, the second one-shot effect never happens, even if it phases out again.
Times are positions in the game's event order.
-/
namespace CR.Until

structure Setup where
  start : Nat          -- the spell / activated ability was put on the stack; the triggered ability triggered
  res : Nat            -- the first one-shot effect would occur (the spell or ability resolves)
  ev : Option Nat      -- when the specified event occurs (none: never)

/-- 610.3a/b: the event has already occurred in the window [start, res) -/
def tooLate (s : Setup) : Bool :=
  match s.ev with
  | some e => decide (s.start ≤ e) && decide (e < s.res)
  | none => false

/-- does the first effect move the object -/
def moves (s : Setup) : Bool := !tooLate s

/-- when the second one-shot effect returns it (none: it never does) -/
def returnAt (s : Setup) : Option Nat := if moves s then s.ev else none

/-- the object is away at time t -/
def away (s : Setup) (t : Nat) : Bool :=
  moves s && decide (s.res ≤ t) && (match s.ev with | some e => decide (t < e) | none => true)

/-! ## 610.3a/b -/

theorem already_happened (s : Setup) (e : Nat) (he : s.ev = some e) (h1 : s.start ≤ e) (h2 : e < s.res) :
    moves s = false ∧ returnAt s = none := by
  simp [moves, returnAt, tooLate, he, h1, h2]

/-- an object that did not move is never away: no time at which it is gone -/
theorem not_moved_never_away (s : Setup) (t : Nat) (h : moves s = false) : away s t = false := by
  simp [away, h]

/-- the event comes after the first effect: the object moves and comes back right after the event -/
theorem event_later (s : Setup) (e : Nat) (he : s.ev = some e) (h : s.res ≤ e) :
    moves s = true ∧ returnAt s = some e := by
  have : ¬ e < s.res := by omega
  simp [moves, returnAt, tooLate, he, this]

/-- the event never occurs: the object moves and stays away -/
theorem event_never (s : Setup) (he : s.ev = none) : moves s = true ∧ returnAt s = none := by
  simp [moves, returnAt, tooLate, he]

/-- the key consequence: while the object is away, the event has not yet occurred. Whenever the
event occurs at or after the start, the object is back (or never left) from then on -/
theorem away_before_event (s : Setup) (e t : Nat) (he : s.ev = some e) (h : away s t = true) : t < e := by
  simp only [away, he, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem back_after_event (s : Setup) (e t : Nat) (he : s.ev = some e) (ht : e ≤ t) : away s t = false := by
  have : ¬ t < e := by omega
  simp [away, he, this]

/-- it is away exactly from the first effect until the event -/
theorem away_window (s : Setup) (e t : Nat) (he : s.ev = some e) (h : s.res ≤ e) :
    away s t = true ↔ s.res ≤ t ∧ t < e := by
  have hm := (event_later s e he h).1
  simp [away, hm, he]

/-! ## 610.3c -/

/-- the controller of an object returned to the battlefield: `spec` = a controller the effect names -/
def returnCtrl (owner : Nat) (spec : Option Nat) : Nat := spec.getD owner

/-- unless otherwise specified: its owner, whoever controlled it when it left -/
theorem returns_to_owner (owner before : Nat) : returnCtrl owner none = owner ∧
    (before ≠ owner → returnCtrl owner none ≠ before) := by
  refine ⟨rfl, fun h e => h ?_⟩
  simp only [returnCtrl, Option.getD_none] at e
  exact e.symm

theorem returns_as_specified (owner pl : Nat) : returnCtrl owner (some pl) = pl := rfl

/-! ## 610.3d / 610.4d -/

/-- two objects waiting on events that occur simultaneously return simultaneously -/
theorem simultaneous_returns (a b : Setup) (e : Nat) (ha : a.ev = some e) (hb : b.ev = some e)
    (ma : moves a = true) (mb : moves b = true) : returnAt a = returnAt b := by
  simp [returnAt, ma, mb, ha, hb]

/-! ## 610.4 phased out "until" -/

structure PO where
  out : Bool := false
  untilP : Bool := false   -- phased out by an "until" effect whose second effect is still due

/-- the first effect: phase out until the event -/
def phaseOutUntil (_ : PO) : PO := { out := true, untilP := true }

/-- 502.1 the untap step's phasing turn-based action for this permanent -/
def untapStep (p : PO) : PO := if p.out && !p.untilP then { out := false, untilP := false } else p

/-- another effect phases it in -/
def otherIn (_ : PO) : PO := { out := false, untilP := false }

/-- it phases out again in the ordinary way -/
def phaseOutPlain (p : PO) : PO := { p with out := true }

/-- the specified event occurs: the second one-shot effect, if still due -/
def event (p : PO) : PO := if p.untilP then { out := false, untilP := false } else p

/-- 610.4a: the untap step does not phase it in -/
theorem untap_step_keeps_out (p : PO) : (untapStep (phaseOutUntil p)).out = true := by
  simp [untapStep, phaseOutUntil]

/-- the event phases it in -/
theorem event_phases_in (p : PO) : (event (phaseOutUntil p)).out = false := by
  simp [event, phaseOutUntil]

/-- 610.4a: phased in by another effect, then out again: the second effect does not happen ... -/
theorem other_in_cancels (p : PO) :
    event (phaseOutPlain (otherIn (phaseOutUntil p))) = phaseOutPlain (otherIn (phaseOutUntil p)) ∧
    (phaseOutPlain (otherIn (phaseOutUntil p))).out = true := by
  simp [event, phaseOutPlain, otherIn]

/-- ... and from then on it is an ordinary phased-out permanent: the untap step phases it in -/
theorem then_ordinary (p : PO) : (untapStep (phaseOutPlain (otherIn (phaseOutUntil p)))).out = false := by
  simp [untapStep, phaseOutPlain, otherIn]

/-- 610.4b/c: with the event already past, it does not phase out at all -/
def phaseOutIf (s : Setup) (p : PO) : PO := if moves s then phaseOutUntil p else p

theorem too_late_no_phase_out (s : Setup) (p : PO) (e : Nat) (he : s.ev = some e) (h1 : s.start ≤ e)
    (h2 : e < s.res) : phaseOutIf s p = p := by
  simp [phaseOutIf, (already_happened s e he h1 h2).1]

end CR.Until
