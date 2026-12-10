import CR.GameTrig
/-!
# 603.2d, 603.2h, 603.3c on the loop's trigger list (R25)

All three act on the list `Gm.collect abil pre post evs` of triggered instances (controller, (object
id, ability key)) that the loop builds from an event batch.

* 603.2d "triggers additional times": every effect of that kind adds a number of extra triggers for
  the instances it names; the count is decided ONCE from the original list (it does not invoke itself,
  extra instances are not multiplied again) and several such effects add up (HOLES-FILLED R25-1).
* 603.2h "do this only once each turn": an instance whose controller has already taken the action
  this turn does not trigger at all.
* 603.3c modal triggered abilities: the controller picks a mode among the legal ones as the ability is
  put on the stack; with no legal mode chosen it is removed.

Not wired into fcAct: that needs a Rules field (hub GameValidAll); GAPS 332.
-/
namespace CR.TrigMulti
open CR CR.Gm CR.SB

abbrev W := Waiting (Nat × Nat)

/-- 603.2d: the effects that add triggers, each as "how many extra times this instance triggers" -/
def extra (fx : List (W → Nat)) (w : W) : Nat := (fx.map (fun f => f w)).sum

/-- 603.2d: determine how many times each instance triggers, then it triggers that many times -/
def more (fx : List (W → Nat)) (l : List W) : List W :=
  l.flatMap fun w => List.replicate (extra fx w + 1) w

/-- with no such effect, the list is the loop's own -/
theorem more_none (l : List W) : more [] l = l := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [more, extra] at *

/-- 603.2d: the result has exactly (1 + additions) copies per original instance (counted over the list) -/
theorem more_length (fx : List (W → Nat)) (l : List W) :
    (more fx l).length = (l.map fun w => extra fx w + 1).sum := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [more] at *

/-- 603.2d: several effects add up: the extra count is the sum of each effect's own extra count -/
theorem extra_append (f1 f2 : List (W → Nat)) (w : W) : extra (f1 ++ f2) w = extra f1 w + extra f2 w := by
  simp [extra]

/-- 603.2d: "doesn't invoke itself": an instance that one effect adds to does not get added to again;
one effect adding n gives n + 1 copies, not (n + 1)^2 -/
theorem more_single (f : W → Nat) (w : W) : more [f] [w] = List.replicate (f w + 1) w := by
  simp [more, extra]

/-- 603.2d: nothing extra triggers when nothing triggered -/
theorem more_nil (fx : List (W → Nat)) : more fx [] = [] := rfl

/-- every instance in the result triggered in the original list (no new abilities) -/
theorem more_sub (fx : List (W → Nat)) (l : List W) (w : W) (h : w ∈ more fx l) : w ∈ l := by
  simp only [more, List.mem_flatMap, List.mem_replicate] at h; obtain ⟨a, ha, _, rfl⟩ := h; exact ha

/-- every original instance still triggers (at least once) -/
theorem more_keeps (fx : List (W → Nat)) (l : List W) (w : W) (h : w ∈ l) : w ∈ more fx l := by
  simp only [more, List.mem_flatMap, List.mem_replicate]; exact ⟨w, h, by omega, rfl⟩

/-- 603.2h: `done c ab`: the controller c already took the action of ability ab this turn -/
def onceT (once : (Nat × Nat) → Bool) (done : Nat → (Nat × Nat) → Bool) (l : List W) : List W :=
  l.filter fun w => !(once w.ab && done w.ctrl w.ab)

/-- 603.2h: an "only once each turn" instance whose action was taken does not trigger -/
theorem onceT_blocks (once : (Nat × Nat) → Bool) (done : Nat → (Nat × Nat) → Bool) (l : List W) (w : W)
    (ho : once w.ab = true) (hd : done w.ctrl w.ab = true) : w ∉ onceT once done l := by
  simp [onceT, ho, hd]

/-- 603.2h: before the action was taken it triggers as usual; other abilities are untouched -/
theorem onceT_keeps (once : (Nat × Nat) → Bool) (done : Nat → (Nat × Nat) → Bool) (l : List W) (w : W)
    (hw : w ∈ l) (h : once w.ab = false ∨ done w.ctrl w.ab = false) : w ∈ onceT once done l := by
  simp only [onceT, List.mem_filter]; refine ⟨hw, ?_⟩; rcases h with h | h <;> simp [h]

/-- 603.3c: the announced mode is the controller's choice if it is legal; no default mode
 is imposed: no legal choice = the ability is removed (none) -/
def modeOf (legal : Nat → Bool) (choice : Option Nat) : Option Nat :=
  match choice with
  | some m => if legal m then some m else none
  | none => none

/-- 603.3c: put on the stack only with a chosen legal mode -/
def putModal (legal : W → Nat → Bool) (choice : W → Option Nat) (l : List W) : List (W × Nat) :=
  l.filterMap fun w => (modeOf (legal w) (choice w)).map fun m => (w, m)

/-- 603.3c: an illegal mode can't be chosen -/
theorem putModal_legal (legal : W → Nat → Bool) (choice : W → Option Nat) (l : List W) (w : W) (m : Nat)
    (h : (w, m) ∈ putModal legal choice l) : legal w m = true := by
  simp only [putModal, List.mem_filterMap] at h
  obtain ⟨a, _, ha⟩ := h
  cases hc : choice a with
  | none => simp [hc, modeOf] at ha
  | some k =>
    simp only [hc, modeOf] at ha
    split at ha
    · simp at ha; obtain ⟨rfl, rfl⟩ := ha; assumption
    · simp at ha

/-- 603.3c: with no mode chosen (or none legal) the ability is removed from the stack -/
theorem putModal_removed (legal : W → Nat → Bool) (choice : W → Option Nat) (l : List W) (w : W)
    (h : ∀ m, choice w = some m → legal w m = false) (m : Nat) : (w, m) ∉ putModal legal choice l := by
  intro hm
  have hl := putModal_legal legal choice l w m hm
  simp only [putModal, List.mem_filterMap] at hm
  obtain ⟨a, _, ha⟩ := hm
  cases hc : choice a with
  | none => simp [hc, modeOf] at ha
  | some k =>
    simp only [hc, modeOf] at ha
    split at ha
    · simp at ha; obtain ⟨rfl, rfl⟩ := ha; rw [h k hc] at hl; cases hl
    · simp at ha

/-- 603.3c: a legal chosen mode puts the ability on the stack with that mode -/
theorem putModal_put (legal : W → Nat → Bool) (choice : W → Option Nat) (l : List W) (w : W) (m : Nat)
    (hw : w ∈ l) (hc : choice w = some m) (hl : legal w m = true) : (w, m) ∈ putModal legal choice l := by
  simp only [putModal, List.mem_filterMap]; exact ⟨w, hw, by simp [hc, modeOf, hl]⟩

/-- the three together on the loop's own trigger list for an event batch -/
def trigList (abil : GO → List GPat) (pre post : Game) (evs : List Event)
    (fx : List (W → Nat)) (once : (Nat × Nat) → Bool) (done : Nat → (Nat × Nat) → Bool) : List W :=
  more fx (onceT once done (collect abil pre post evs))

/-- 603.2h before 603.2d: an instance blocked by "only once each turn" is not multiplied back -/
theorem trigList_blocks (abil : GO → List GPat) (pre post : Game) (evs : List Event)
    (fx : List (W → Nat)) (once : (Nat × Nat) → Bool) (done : Nat → (Nat × Nat) → Bool) (w : W)
    (ho : once w.ab = true) (hd : done w.ctrl w.ab = true) : w ∉ trigList abil pre post evs fx once done :=
  fun h => onceT_blocks once done _ w ho hd (more_sub fx _ w h)

end CR.TrigMulti
