import CR.GameEff
import CR.GameMove
/-!
# 701.26 tap and untap as actions, with events

* 701.26a tap = turn sideways; an already tapped permanent can't be tapped again: no event
* 701.26b untap = straighten; an untapped permanent can't be untapped: no event
* events let "whenever ~ becomes tapped" (603.2) see it; 120.8-style: no change = no event
-/
namespace CR.Gm
open CR

def setTap (g : Game) (t : Nat) (on : Bool) : Game :=
  match findBf g t with
  | none => g
  | some o =>
    if o.p.tapped == on || (on && g.costNoTap t) then g else   -- R9 (F): a cost tap the one step replaced by nothing
    { onObj g t (fun x => { x with p := { x.p with tapped := on } }) with evs := g.evs ++ [.tap t on] }

/-! ## Theorems (all states) -/

/-- 701.26a/b: tapping a tapped (untapping an untapped) permanent changes nothing. -/
theorem tap_same (g : Game) (t : Nat) (on : Bool) (o : GO) (hf : findBf g t = some o) (h : o.p.tapped = on) :
    setTap g t on = g := by simp [setTap, hf, h]

/-- a real tap or untap emits exactly one event. -/
theorem tap_event (g : Game) (t : Nat) (on : Bool) (o : GO) (hf : findBf g t = some o) (h : o.p.tapped ≠ on)
    (hc : (on && g.costNoTap t) = false) :
    (setTap g t on).evs = g.evs ++ [.tap t on] := by
  have : (o.p.tapped == on) = false := by simpa using h
  simp only [setTap, hf, this, Bool.false_or, hc]; simp

/-- tapping never creates, removes or renumbers objects. -/
theorem tap_ids (g : Game) (t : Nat) (on : Bool) : (setTap g t on).objs.map (·.p.id) = g.objs.map (·.p.id) := by
  unfold setTap; split
  · rfl
  · split
    · rfl
    · simp [onObj, List.map_map]; intro x _; split <;> rfl

theorem tap_gone (g : Game) (t : Nat) (on : Bool) (h : findBf g t = none) : setTap g t on = g := by
  simp [setTap, h]

end CR.Gm
