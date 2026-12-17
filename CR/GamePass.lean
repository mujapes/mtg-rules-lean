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

/-- 117.4, 800.4j and 805.5b: count seats still in the game, or their
distinct teams when turns are shared. -/
def passLimit (n : Nat) (g : Game) : Nat :=
  let liveSeats := (List.range n).filter (fun seat => (g.pls[seat]?).any (fun pl => !pl.lost))
  if teamTurns g then min n ((liveSeats.map (teamOf g)).eraseDups.length)
  else if g.pls.length = n then min n liveSeats.length
  else n

theorem passLimit_le (n : Nat) (g : Game) : passLimit n g ≤ n := by
  unfold passLimit
  split
  · exact Nat.min_le_left _ _
  · split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

/-- Priority rotates to living seats. A shared game's opposing team
takes priority ahead of another representative of the holder's team. -/
def passNext (t : CR.Table) (g : Game) (holder : Nat) : Nat :=
  let live := if g.pls.length = t.n then nextSeatOffset t.n g holder (fun _ => true) else none
  let offset := if teamTurns g then
    (nextSeatOffset t.n g holder (fun seat => teamOf g seat != teamOf g holder)).orElse (fun _ => live)
    else live
  (holder + 1 + offset.getD 0) % t.n

theorem passNext_lt (t : CR.Table) (g : Game) (holder : Nat) : passNext t g holder < t.n :=
  Nat.mod_lt _ t.hn

/-- After resolution, priority belongs to the active seat if it is
still in the game. During an abandoned turn it goes to the next live seat. -/
def resolutionPriority (t : CR.Table) (g : Game) (active : Nat) : Nat :=
  if g.pls.length == t.n && !(g.pls[active]?).any (fun seat => !seat.lost) then passNext t g active
  else active

theorem resolutionPriority_lt (t : CR.Table) (g : Game) (active : Nat) (bounded : active < t.n) :
    resolutionPriority t g active < t.n := by
  unfold resolutionPriority
  split
  · exact passNext_lt t g active
  · exact bounded

/-- A forced handoff from a departed priority holder does not count
as a pass. The incomplete-roster convention still supports isolated fixtures. -/
def passesAfterInput (n : Nat) (p : PS) : Nat :=
  if p.s.g.pls.length == n && !(p.s.g.pls[p.holder]?).any (fun seat => !seat.lost) then p.passes
  else p.passes + 1

def gpassPrepared (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS) : PS :=
  if passesAfterInput t.n p < passLimit t.n p.s.g then { p with holder := passNext t p.s.g p.holder, passes := passesAfterInput t.n p }
  else match p.s.stack with
    | [] => { p with passes := 0, stepDone := true }
    | _ :: _ =>
      let resolved := resolveTopPrepared abil eff t.n p.active p.s
      { p with s := resolved, holder := resolutionPriority t resolved.g p.active, passes := 0 }

/-- A standalone pass uses the standalone top-of-stack resolver. The
input loop uses `gpassPrepared` so it can collect its own event batch. -/
def gpass (t : CR.Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (p : PS) : PS :=
  gpassPrepared t abil (observeResolution abil eff) p

def gact (p : PS) (x : Nat × Nat) : PS := { p with s := { p.s with stack := x :: p.s.stack }, passes := 0 }

#guard
  let living : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { living with lost := true }
  let game : Game := { objs := [], pls := [lost, living, lost, living], fresh := 1 }
  let t : CR.Table := ⟨4, by decide⟩
  let waiting : PS := { s := { g := game, stack := [(0, 1)] }, active := 0, holder := 0, passes := 0 }
  let resolve (_ : Nat × Nat) (w : WG) := w
  let handedOff := gpassPrepared t (fun _ => []) resolve waiting
  let passed := gpassPrepared t (fun _ => []) resolve handedOff
  let resolved := gpassPrepared t (fun _ => []) resolve passed
  handedOff.holder == 1 && handedOff.passes == 0 && handedOff.s.stack.length == 1 &&
    passed.holder == 3 && passed.passes == 1 && resolved.s.stack.isEmpty &&
    resolved.holder == 1 && resolved.passes == 0

/-! ## Theorems (all game states, all effects) -/

theorem gpass_prepared_rotates (t) (abil) (eff) (p : PS) (h : passesAfterInput t.n p < passLimit t.n p.s.g) :
    (gpassPrepared t abil eff p).holder = passNext t p.s.g p.holder ∧ (gpassPrepared t abil eff p).s = p.s := by
  unfold gpassPrepared; rw [if_pos h]; exact ⟨rfl, rfl⟩

/-- A departed holder transfers the unfinished priority window without
adding a pass from a seat that is no longer in the game. -/
theorem departed_holder_keeps_pass_count (t : CR.Table) (abil eff) (p : PS)
    (roster : p.s.g.pls.length = t.n)
    (departed : (p.s.g.pls[p.holder]?).any (fun seat => !seat.lost) = false)
    (unfinished : p.passes < passLimit t.n p.s.g) :
    (gpassPrepared t abil eff p).passes = p.passes := by
  simp [gpassPrepared, passesAfterInput, roster, departed, unfinished]

/-- 805.5b: a shared team's pass gives priority to a live opposing team
when there are teams left to pass. -/
theorem gpass_prepared_opposing (t : CR.Table) (abil eff) (p : PS)
    (hs : teamTurns p.s.g = true) (hround : passesAfterInput t.n p < passLimit t.n p.s.g)
    (h : ∃ k, k < t.n ∧ (p.s.g.pls[(p.holder + 1 + k) % t.n]?).any (fun x => !x.lost) = true ∧
      teamOf p.s.g ((p.holder + 1 + k) % t.n) ≠ teamOf p.s.g p.holder) :
    teamOf p.s.g (gpassPrepared t abil eff p).holder ≠ teamOf p.s.g p.holder := by
  obtain ⟨k, hk, hteam⟩ := opposingOffset_some t.n p.s.g p.holder h
  rw [(gpass_prepared_rotates t abil eff p hround).1]
  simpa [passNext, hs, hk] using hteam

/-- 117.4 + 117.3b + 117.5: a completed round on a non-empty stack resolves the top,
gives the appropriate living seat priority, and the game is ready (no SBA, nothing waiting). -/
theorem gpass_prepared_resolves (t) (abil) (eff) (p : PS) (h : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack ≠ []) :
    (gpassPrepared t abil eff p).holder = resolutionPriority t (gpassPrepared t abil eff p).s.g p.active ∧ (gpassPrepared t abil eff p).passes = 0 ∧
    applies (gpassPrepared t abil eff p).s.g = false ∧ (gpassPrepared t abil eff p).s.pend = [] := by
  unfold gpassPrepared; rw [if_neg h]
  cases hst : p.s.stack with
  | nil => exact absurd hst hs
  | cons x rest =>
    simp only
    exact ⟨trivial, trivial, resolve_prepared_ready abil eff t.n p.active p.s (by simp [hst])⟩

/-- 500.2: the step ends only when everyone passed in succession with an empty stack. -/
theorem gpass_prepared_step_end (t) (abil) (eff) (p : PS) (hd : p.stepDone = false)
    (he : (gpassPrepared t abil eff p).stepDone = true) : ¬ passesAfterInput t.n p < passLimit t.n p.s.g ∧ p.s.stack = [] := by
  unfold gpassPrepared at he; split at he
  · simp_all
  · rename_i h; refine ⟨h, ?_⟩
    cases hst : p.s.stack with
    | nil => rfl
    | cons x rest => rw [hst] at he; simp_all

theorem gpass_rotates (t) (abil) (eff) (p : PS) (h : passesAfterInput t.n p < passLimit t.n p.s.g) :
    (gpass t abil eff p).holder = passNext t p.s.g p.holder ∧ (gpass t abil eff p).s = p.s :=
  gpass_prepared_rotates t abil _ p h

theorem gpass_opposing (t : CR.Table) (abil eff) (p : PS)
    (hs : teamTurns p.s.g = true) (hround : passesAfterInput t.n p < passLimit t.n p.s.g)
    (h : ∃ k, k < t.n ∧ (p.s.g.pls[(p.holder + 1 + k) % t.n]?).any (fun x => !x.lost) = true ∧
      teamOf p.s.g ((p.holder + 1 + k) % t.n) ≠ teamOf p.s.g p.holder) :
    teamOf p.s.g (gpass t abil eff p).holder ≠ teamOf p.s.g p.holder :=
  gpass_prepared_opposing t abil _ p hs hround h

theorem gpass_resolves (t) (abil) (eff) (p : PS)
    (h : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack ≠ []) :
    (gpass t abil eff p).holder = resolutionPriority t (gpass t abil eff p).s.g p.active ∧ (gpass t abil eff p).passes = 0 ∧
    applies (gpass t abil eff p).s.g = false ∧ (gpass t abil eff p).s.pend = [] :=
  gpass_prepared_resolves t abil _ p h hs

theorem gpass_step_end (t) (abil) (eff) (p : PS) (hd : p.stepDone = false)
    (he : (gpass t abil eff p).stepDone = true) : ¬ passesAfterInput t.n p < passLimit t.n p.s.g ∧ p.s.stack = [] :=
  gpass_prepared_step_end t abil _ p hd he

/-- 117.3c: acting keeps priority with the same player and resets the pass count. -/
theorem gact_keeps (p : PS) (x : Nat × Nat) :
    (gact p x).holder = p.holder ∧ (gact p x).passes = 0 ∧ (gact p x).s.stack = x :: p.s.stack :=
  ⟨rfl, rfl, rfl⟩

end CR.Gm
