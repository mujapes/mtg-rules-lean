import CR.GameTurnLoop
import CR.GamePass
/-!
# Whole game flow: turn steps + priority (500.2, 117.3a, 502.4, 514.3)

* 500.2  a step ends only when all players pass in succession with an empty stack
         (GamePass sets stepDone exactly then); only then does the game move to the next step
* 117.3a at the start of each step (that has priority) the active player receives priority
* 502.4 / 514.3 no player receives priority in the untap step or (normally) cleanup:
         those steps end at once (514.3a: if cleanup leads to SBAs/triggers, players get priority, then another cleanup)
A move is one player decision: pass (`none`) or put something on the stack (`some x`).
`move` is total: every state and every decision has exactly one next state.
-/
namespace CR.Gm
open CR

structure FS where
  pos : TurnPos
  ps  : PS
  again : Bool := false   -- 514.3a: this cleanup had SBAs/triggers, so another cleanup follows

def noPrio : Step → Bool
  | .untap | .cleanup => true
  | _ => false

/-- 514.3a: cleanup "acted" when SBAs would apply or triggers wait after its actions -/
def cleanupActs (s : WG) : Bool := applies s.g || !s.pend.isEmpty

def advStep (n : Nat) (attacked : Bool) (fs : FS) : FS :=
  let p := if fs.pos.step = .cleanup && fs.again then fs.pos else advance n attacked fs.pos
  let s := { fs.ps.s with g := enter p fs.ps.s.g }
  let act := p.step = .cleanup && cleanupActs s
  { pos := p, again := act,
    ps := { s := s, active := p.active, holder := p.active,
            passes := 0, stepDone := noPrio p.step && !act } }

def move (t : Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (attacked : Bool)
    (fs : FS) (d : Option (Nat × Nat)) : FS :=
  if fs.ps.stepDone then advStep t.n attacked fs
  else match d with
    | none => { fs with ps := gpassPrepared t abil eff fs.ps }
    | some x => { fs with ps := gact fs.ps x }

/-- 500.2: the step changes only from a finished step -/
theorem step_changes_only_when_done (t abil eff a) (fs : FS) (d)
    (h : (move t abil eff a fs d).pos ≠ fs.pos) : fs.ps.stepDone = true := by
  unfold move at h
  split at h
  · assumption
  · split at h <;> simp at h

/-- 117.3a: after a step change the active player holds priority, no passes counted -/
theorem new_step_ap_priority (t abil eff a) (fs : FS) (d) (h : fs.ps.stepDone = true) :
    (move t abil eff a fs d).ps.holder = (move t abil eff a fs d).pos.active ∧
    (move t abil eff a fs d).ps.passes = 0 := by
  simp [move, h, advStep]

/-- 502.4: the untap step hands straight on (no priority) -/
theorem untap_no_priority (n a) (fs : FS) (hs : (advStep n a fs).pos.step = .untap) :
    (advStep n a fs).ps.stepDone = true := by
  simp only [advStep] at *
  rw [hs]; simp [noPrio]

/-- 514.3: a cleanup with nothing happening hands straight on -/
theorem quiet_cleanup_no_priority (n a) (fs : FS) (hs : (advStep n a fs).pos.step = .cleanup)
    (hq : cleanupActs (advStep n a fs).ps.s = false) : (advStep n a fs).ps.stepDone = true := by
  simp only [advStep] at *
  simp_all [noPrio]

/-- an action (cast/activate) never changes the step: the stack must resolve first -/
theorem action_keeps_step (t abil eff a) (fs : FS) (x) (h : fs.ps.stepDone = false) :
    (move t abil eff a fs (some x)).pos = fs.pos := by
  simp [move, h]

/-- 514.3a: a cleanup step that acted is followed by another cleanup step -/
theorem cleanup_repeats (n a) (fs : FS) (hc : fs.pos.step = .cleanup) (ha : fs.again = true) :
    (advStep n a fs).pos = fs.pos := by
  simp [advStep, hc, ha]

/-- 514.3a: a cleanup with SBAs or waiting triggers gives priority (step not done) -/
theorem cleanup_acts_priority (n a) (fs : FS) (h : (advStep n a fs).pos.step = .cleanup)
    (hact : cleanupActs (advStep n a fs).ps.s = true) : (advStep n a fs).ps.stepDone = false := by
  simp only [advStep] at *
  simp_all

end CR.Gm
