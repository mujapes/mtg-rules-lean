/-! Rules that read a turn that may not exist (HOLES #44, #58).
302.6: "continuously controlled since their most recent turn began" — a player who
has had no turn yet has no such turn. 502.2: day/night uses "the previous turn's
active player" — none on the first turn.
Model: turn history = Option. The rules as written are partial functions (defined
only on `some`). Proved: the perfected totalisations
(#44: no turn yet -> not satisfied, i.e. still summoning sick;
 #58: no previous turn -> no day/night change)
agree with the written rules wherever those are defined. -/

/-- 302.6 written: only when a most-recent turn start `t` exists -/
def sick302 (t controlledSince : Nat) : Bool := !(decide (controlledSince ≤ t))

def sickP (turn : Option Nat) (since : Nat) : Bool :=
  match turn with
  | some t => sick302 t since
  | none => true

theorem sickP_refines (t s : Nat) : sickP (some t) s = sick302 t s := rfl
theorem sickP_noturn (s : Nat) : sickP none s = true := rfl

/-- 502.2 written: change day/night by spells cast by previous active player -/
def dn502 (spellsPrev : Nat) (isDay : Bool) : Bool :=
  if isDay then (if spellsPrev = 0 then false else true)
  else (if spellsPrev ≥ 2 then true else false)

def dnP (prev : Option Nat) (isDay : Bool) : Bool :=
  match prev with
  | some n => dn502 n isDay
  | none => isDay

theorem dnP_refines (n : Nat) (d : Bool) : dnP (some n) d = dn502 n d := rfl
theorem dnP_first (d : Bool) : dnP none d = d := rfl
