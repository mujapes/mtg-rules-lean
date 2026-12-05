/-! Hole 231 (704.3): the SBA check repeats while any SBA is performed.
Model: a state has a natural-number msr = objects + counters + players in game
+ number of "one-shot slots" still open (speed unset, sector unset, ...).
Assumption (to be checked rule by rule, list below): every performed SBA strictly
lowers the msr. Then the repeat loop terminates. -/

structure St where
  objects  : Nat   -- permanents/tokens/copies that can be removed (704.5d-k,m,s,t,v,w,z; 704.6d,e)
  counters : Nat   -- 704.5q, 704.5r remove counters
  players  : Nat   -- 704.5a-c, 704.6a-c remove players
  slots    : Nat   -- unset one-shot values: speed (704.5aa), sector (704.5u), protector (704.5x,y)
                   -- NOTE 704.5n/p (unattach) lower "attachments": folded into slots
deriving Repr

def msr (s : St) : Nat := s.objects + s.counters + s.players + s.slots

-- One SBA round: returns none if nothing applied, or some new state.
variable (step : St → Option St)

/-- The loop, by well-founded recursion on the msr. Termination is exactly
the hypothesis `dec`: every applied round lowers the msr. -/
def loop (dec : ∀ s s', step s = some s' → msr s' < msr s) (s : St) : St :=
  match h : step s with
  | none => s
  | some s' =>
    have : msr s' < msr s := dec s s' h
    loop dec s'
termination_by msr s

/-- Bound: the loop runs at most `msr s` rounds. -/
def rounds (dec : ∀ s s', step s = some s' → msr s' < msr s) (s : St) : Nat :=
  match h : step s with
  | none => 0
  | some s' =>
    have : msr s' < msr s := dec s s' h
    rounds dec s' + 1
termination_by msr s

theorem rounds_le (dec : ∀ s s', step s = some s' → msr s' < msr s) (s : St) :
    rounds step dec s ≤ msr s := by
  unfold rounds
  split
  · exact Nat.zero_le _
  · rename_i s' h
    have hl := dec s s' h
    have ih := rounds_le dec s'
    dsimp only
    omega
termination_by msr s
decreasing_by all_goals (rename_i hh; exact dec _ _ hh)

/-! Rule-by-rule check of `dec` (paper, to become lemmas):
 5a-c lose game: players-1.  5d,e token/copy ceases: objects-1.  5f-k,m,s,v,w,z, 6d,6e: object leaves battlefield/zone or returns to deck: objects-1 (6d moves gy->command: counted as an "eligible" object leaving the eligible set — needs its own slot! see 704.6d: only "since last check", so one-shot per move).
 5n,p unattach: attachments-1.  5q,r: counters-1 or more.  5t dungeon removed: objects-1.
 5u,x,y,aa: slot filled.  CAVEAT 5x/5y: a protector can become illegal again later (player leaves) — but players fell by 1 then, so msr still drops overall. -/

/-! ## Per-rule lemmas: each SBA kind lowers the measure.
Abstraction: an SBA kind is applicable only when its field is positive
(there is a player at 0 life, a token off-battlefield, an unset speed slot, ...). -/

inductive Kind where
  | losePlayer    -- 704.5a,b,c ; 704.6a,b,c
  | removeObject  -- 704.5d,e,f,g,h,i,j,k,m,s,t,v,w,z ; 704.6d,e,f
  | removeCounter -- 704.5q (removes >=2), 704.5r
  | fillSlot      -- 704.5n,p (unattach), 704.5u, 704.5x,y, 704.5aa
deriving DecidableEq

def applicable : Kind → St → Bool
  | .losePlayer,    s => s.players  > 0
  | .removeObject,  s => s.objects  > 0
  | .removeCounter, s => s.counters > 0
  | .fillSlot,      s => s.slots    > 0

def apply : Kind → St → St
  | .losePlayer,    s => { s with players  := s.players  - 1 }
  | .removeObject,  s => { s with objects  := s.objects  - 1 }
  | .removeCounter, s => { s with counters := s.counters - 1 }
  | .fillSlot,      s => { s with slots    := s.slots    - 1 }

theorem apply_dec (k : Kind) (s : St) (h : applicable k s = true) :
    msr (apply k s) < msr s := by
  cases k <;> simp [applicable, apply, msr] at * <;> omega

/-- A concrete round: perform the first applicable kind (APNAP/simultaneity
abstracted away). -/
def stepK (s : St) : Option St :=
  if applicable .losePlayer s then some (apply .losePlayer s)
  else if applicable .removeObject s then some (apply .removeObject s)
  else if applicable .removeCounter s then some (apply .removeCounter s)
  else if applicable .fillSlot s then some (apply .fillSlot s)
  else none

theorem stepK_dec : ∀ s s', stepK s = some s' → msr s' < msr s := by
  intro s s' h
  unfold stepK at h
  split at h
  · cases h; exact apply_dec _ _ (by assumption)
  split at h
  · cases h; exact apply_dec _ _ (by assumption)
  split at h
  · cases h; exact apply_dec _ _ (by assumption)
  split at h
  · cases h; exact apply_dec _ _ (by assumption)
  · cases h

/-- The concrete SBA loop terminates, unconditionally. -/
def sbaLoop : St → St := loop stepK stepK_dec

/-! REMAINING MODEL DEBT (honest list):
 * 704.6d: FIXED below (loop3, triple measure).
   removeObject only because "put into zone since last check" is one-shot — needs
   a `fresh` slot per zone move to be faithful.
 * 704.5x/y: FIXED below with lexicographic (players, rest) measure: loopLex.
   leaves (players-1), so slots can be refilled; measure must be lexicographic
   (players first). Current flat sum is unsound for that case.
 * Abstraction drops which object/player — fine for termination, not for results. -/

/-! ## Fix for 704.5x/y: losing a player may reopen protector slots (one per
battle, so at most `objects`). Use a lexicographic measure (players, rest). -/

def rest (s : St) : Nat := s.objects + s.counters + s.slots

/-- lose a player and reopen `k ≤ objects` protector slots -/
def loseReopen (k : Nat) (s : St) : St := { s with players := s.players - 1, slots := s.slots + k }

theorem loseReopen_lex (k : Nat) (s : St) (hp : s.players > 0) :
    (loseReopen k s).players < s.players := by
  simp [loseReopen]; omega

/-- Generic lexicographic loop: each round lowers players, or keeps players and lowers rest. -/
def loopLex (step : St → Option St)
    (dec : ∀ s s', step s = some s' →
      s'.players < s.players ∨ (s'.players = s.players ∧ rest s' < rest s))
    (s : St) : St :=
  match h : step s with
  | none => s
  | some s' =>
    have := dec s s' h
    loopLex step dec s'
termination_by (s.players, rest s)
decreasing_by
  rcases this with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h1
  · rw [h1]; exact Prod.Lex.right _ h2

/-! ## Fix for 704.6d: a commander dying by an SBA (objects-1) creates a "fresh
move" marker (slots+1) that 704.6d later consumes (slots-1). Flat sum stays
equal on the first step, so use the triple (players, objects, counters+slots). -/

def rest2 (s : St) : Nat := s.counters + s.slots

def Lt3 (a b : St) : Prop :=
  a.players < b.players ∨ (a.players = b.players ∧ (a.objects < b.objects ∨
    (a.objects = b.objects ∧ rest2 a < rest2 b)))

def loop3 (step : St → Option St)
    (dec : ∀ s s', step s = some s' → Lt3 s' s) (s : St) : St :=
  match h : step s with
  | none => s
  | some s' =>
    have := dec s s' h
    loop3 step dec s'
termination_by (s.players, s.objects, rest2 s)
decreasing_by
  rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
  · exact Prod.Lex.left _ _ h1
  · rw [h1]; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
  · rw [h1, h2]; exact Prod.Lex.right _ (Prod.Lex.right _ h3)

/-- commander dies to an SBA: leaves battlefield, gets a fresh marker -/
def cmdDies (s : St) : St := { s with objects := s.objects - 1, slots := s.slots + 1 }
/-- 704.6d consumes the marker (moved to command zone or declined) -/
def cmdReturn (s : St) : St := { s with slots := s.slots - 1 }

theorem cmdDies_lt (s : St) (h : s.objects > 0) : Lt3 (cmdDies s) s := by
  unfold Lt3 cmdDies; simp; omega
theorem cmdReturn_lt (s : St) (h : s.slots > 0) : Lt3 (cmdReturn s) s := by
  unfold Lt3 cmdReturn rest2; simp; omega
