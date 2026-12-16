import CR.GamePrio
import CR.Priority
/-!
# Priority passing on the combined game (117.3-117.4, 608, 500.2)

Priority.lean's round logic, with resolution = GamePrio.resolveTopPrepared on the whole game.
* 117.3d a pass that is not the last in a round hands priority on
* 117.4  all players pass in succession: top object resolves (then the active player gets
         priority, 117.3b, after the 117.5 window) — or, on an empty stack, the step ends
* 117.3c casting/activating: object goes on the stack, the same player keeps priority
-/
namespace CR.Gm

structure PS where
  s        : WG
  active   : Nat
  holder   : Nat
  passes   : Nat
  stepDone : Bool := false

/-- Live seats in cyclic turn order, searched by their offsets from the current seat. -/
def nextSeatOffset (n : Nat) (g : Game) (cur : Nat) (eligible : Nat → Bool) : Option Nat :=
  (List.range n).find? fun k =>
    let seat := (cur + 1 + k) % n
    (g.pls[seat]?).any (fun x => !x.lost) && eligible seat

/-- If any live opposing seat is available, the shared seat search selects one. -/
theorem opposingOffset_some (n : Nat) (g : Game) (cur : Nat)
    (h : ∃ k, k < n ∧ (g.pls[(cur + 1 + k) % n]?).any (fun x => !x.lost) = true ∧
      teamOf g ((cur + 1 + k) % n) ≠ teamOf g cur) :
    ∃ k, nextSeatOffset n g cur (fun seat => teamOf g seat != teamOf g cur) = some k ∧
      teamOf g ((cur + 1 + k) % n) ≠ teamOf g cur := by
  unfold nextSeatOffset
  cases he : (List.range n).find? (fun k =>
      (g.pls[(cur + 1 + k) % n]?).any (fun x => !x.lost) &&
        teamOf g ((cur + 1 + k) % n) != teamOf g cur) with
  | some k =>
    have hm := List.find?_some he
    simp only [Bool.and_eq_true] at hm
    exact ⟨k, rfl, by simpa using hm.2⟩
  | none =>
    obtain ⟨k, hk, hlive, hteam⟩ := h
    have hm := List.find?_eq_none.mp he k (List.mem_range.mpr hk)
    simp [hlive, hteam] at hm

/-- 117.4 / 805.5b: one pass for each live team in Two-Headed Giant. -/
def passLimit (n : Nat) (g : Game) : Nat :=
  if teamTurns g then
    let liveSeats := (List.range n).filter (fun seat => (g.pls[seat]?).any (fun pl => !pl.lost))
    let liveTeams := (liveSeats.map (teamOf g)).eraseDups
    min n liveTeams.length
  else n

theorem passLimit_le (n : Nat) (g : Game) : passLimit n g ≤ n := by
  unfold passLimit
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- 805.5: the holder seat represents a team in Two-Headed Giant. -/
def passNext (t : CR.Table) (g : Game) (holder : Nat) : Nat :=
  let offset := if teamTurns g then nextSeatOffset t.n g holder (fun seat => teamOf g seat != teamOf g holder) else none
  (holder + 1 + offset.getD 0) % t.n

theorem passNext_lt (t : CR.Table) (g : Game) (holder : Nat) : passNext t g holder < t.n :=
  Nat.mod_lt _ t.hn

def gpassPrepared (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS) : PS :=
  if p.passes + 1 < passLimit t.n p.s.g then { p with holder := passNext t p.s.g p.holder, passes := p.passes + 1 }
  else match p.s.stack with
    | [] => { p with passes := 0, stepDone := true }
    | _ :: _ => { p with s := resolveTopPrepared abil eff t.n p.active p.s, holder := p.active, passes := 0 }

/-- A standalone pass uses the standalone top-of-stack resolver. The
input loop uses `gpassPrepared` so it can collect its own event batch. -/
def gpass (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS) : PS :=
  gpassPrepared t abil (observeResolution abil eff) p

def gact (p : PS) (x : Nat × Nat) : PS := { p with s := { p.s with stack := x :: p.s.stack }, passes := 0 }

/-! ## Theorems (all game states, all effects) -/

theorem gpass_prepared_rotates (t) (abil) (eff) (p : PS) (h : p.passes + 1 < passLimit t.n p.s.g) :
    (gpassPrepared t abil eff p).holder = passNext t p.s.g p.holder ∧ (gpassPrepared t abil eff p).s = p.s := by
  unfold gpassPrepared; rw [if_pos h]; exact ⟨rfl, rfl⟩

/-- 805.5b: a shared team's pass gives priority to a live opposing team
when there are teams left to pass. -/
theorem gpass_prepared_opposing (t : CR.Table) (abil eff) (p : PS)
    (hs : teamTurns p.s.g = true) (hround : p.passes + 1 < passLimit t.n p.s.g)
    (h : ∃ k, k < t.n ∧ (p.s.g.pls[(p.holder + 1 + k) % t.n]?).any (fun x => !x.lost) = true ∧
      teamOf p.s.g ((p.holder + 1 + k) % t.n) ≠ teamOf p.s.g p.holder) :
    teamOf p.s.g (gpassPrepared t abil eff p).holder ≠ teamOf p.s.g p.holder := by
  obtain ⟨k, hk, hteam⟩ := opposingOffset_some t.n p.s.g p.holder h
  rw [(gpass_prepared_rotates t abil eff p hround).1]
  simpa [passNext, hs, hk] using hteam

/-- 117.4 + 117.3b + 117.5: a completed round on a non-empty stack resolves the top,
gives the active player priority, and the game is ready (no SBA, nothing waiting). -/
theorem gpass_prepared_resolves (t) (abil) (eff) (p : PS) (h : ¬ p.passes + 1 < passLimit t.n p.s.g) (hs : p.s.stack ≠ []) :
    (gpassPrepared t abil eff p).holder = p.active ∧ (gpassPrepared t abil eff p).passes = 0 ∧
    applies (gpassPrepared t abil eff p).s.g = false ∧ (gpassPrepared t abil eff p).s.pend = [] := by
  unfold gpassPrepared; rw [if_neg h]
  cases hst : p.s.stack with
  | nil => exact absurd hst hs
  | cons x rest =>
    simp only
    exact ⟨trivial, trivial, resolve_prepared_ready abil eff t.n p.active p.s (by simp [hst])⟩

/-- 500.2: the step ends only when everyone passed in succession with an empty stack. -/
theorem gpass_prepared_step_end (t) (abil) (eff) (p : PS) (hd : p.stepDone = false)
    (he : (gpassPrepared t abil eff p).stepDone = true) : ¬ p.passes + 1 < passLimit t.n p.s.g ∧ p.s.stack = [] := by
  unfold gpassPrepared at he; split at he
  · simp_all
  · rename_i h; refine ⟨h, ?_⟩
    cases hst : p.s.stack with
    | nil => rfl
    | cons x rest => rw [hst] at he; simp_all

theorem gpass_rotates (t) (abil) (eff) (p : PS) (h : p.passes + 1 < passLimit t.n p.s.g) :
    (gpass t abil eff p).holder = passNext t p.s.g p.holder ∧ (gpass t abil eff p).s = p.s :=
  gpass_prepared_rotates t abil _ p h

theorem gpass_opposing (t : CR.Table) (abil eff) (p : PS)
    (hs : teamTurns p.s.g = true) (hround : p.passes + 1 < passLimit t.n p.s.g)
    (h : ∃ k, k < t.n ∧ (p.s.g.pls[(p.holder + 1 + k) % t.n]?).any (fun x => !x.lost) = true ∧
      teamOf p.s.g ((p.holder + 1 + k) % t.n) ≠ teamOf p.s.g p.holder) :
    teamOf p.s.g (gpass t abil eff p).holder ≠ teamOf p.s.g p.holder :=
  gpass_prepared_opposing t abil _ p hs hround h

theorem gpass_resolves (t) (abil) (eff) (p : PS)
    (h : ¬ p.passes + 1 < passLimit t.n p.s.g) (hs : p.s.stack ≠ []) :
    (gpass t abil eff p).holder = p.active ∧ (gpass t abil eff p).passes = 0 ∧
    applies (gpass t abil eff p).s.g = false ∧ (gpass t abil eff p).s.pend = [] :=
  gpass_prepared_resolves t abil _ p h hs

theorem gpass_step_end (t) (abil) (eff) (p : PS) (hd : p.stepDone = false)
    (he : (gpass t abil eff p).stepDone = true) : ¬ p.passes + 1 < passLimit t.n p.s.g ∧ p.s.stack = [] :=
  gpass_prepared_step_end t abil _ p hd he

/-- 117.3c: acting keeps priority with the same player and resets the pass count. -/
theorem gact_keeps (p : PS) (x : Nat × Nat) :
    (gact p x).holder = p.holder ∧ (gact p x).passes = 0 ∧ (gact p x).s.stack = x :: p.s.stack :=
  ⟨rfl, rfl, rfl⟩

end CR.Gm
