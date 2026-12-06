import CR.GameLayers
import CR.GameTurnLoop
/-!
# Effect durations: 514.2 "until end of turn" effects end in cleanup; 611.2 others persist

Effects carry a duration tag. Cleanup (514.2) removes damage AND ends every "until end of
turn" / "this turn" effect simultaneously. Effects with other durations are untouched.
P/T after cleanup are recomputed from what remains (GameLayers.refresh).
-/
namespace CR.Gm
open CR

inductive Dur where
  | eot          -- until end of turn / this turn (514.2)
  | static       -- from a static ability: as long as the source says (611.3)
  | forever      -- no stated duration (611.2a)
deriving DecidableEq, Repr

structure DEff where
  obj : Nat
  eff : CEff (Int × Int)
  dur : Dur

def live (ds : List DEff) : List (Nat × CEff (Int × Int)) := ds.map fun d => (d.obj, d.eff)

/-- 514.2 second half: "until end of turn" effects end. -/
def endEot (ds : List DEff) : List DEff := ds.filter (·.dur != .eot)

/-- cleanup on game + effects: damage removed, eot effects end, P/T recomputed. -/
def cleanupD (base : Nat → Int × Int) (ds : List DEff) (g : Game) : Game × List DEff :=
  let ds' := endEot ds
  (refresh base (live ds') (cleanupG g), ds')

/-! ## Theorems -/

theorem endEot_none (ds : List DEff) : ∀ d ∈ endEot ds, d.dur ≠ .eot := by
  intro d hd; simp [endEot, List.mem_filter] at hd; exact hd.2

theorem endEot_keeps (ds : List DEff) (d : DEff) (hd : d ∈ ds) (h : d.dur ≠ .eot) : d ∈ endEot ds := by
  simp [endEot, List.mem_filter]; exact ⟨hd, h⟩

theorem endEot_idem (ds : List DEff) : endEot (endEot ds) = endEot ds := by
  simp [endEot, List.filter_filter]

/-- prowess-style example, generally: a +x/+x until-end-of-turn effect no longer counts after cleanup. -/
theorem eot_gone_after_cleanup (base ds g) : ∀ d ∈ (cleanupD base ds g).2, d.dur ≠ .eot :=
  endEot_none ds

/-! ## in the turn loop: tick with effects -/

def tickD (base : Nat → Int × Int) (n : Nat) (attacked : Bool) (x : (TurnPos × Game) × List DEff) :
    (TurnPos × Game) × List DEff :=
  let t := tick n attacked x.1
  if t.1.step = .cleanup then
    let r := cleanupD base x.2 x.1.2
    ((t.1, r.1), r.2)
  else (t, x.2)

/-- outside cleanup the turn loop is exactly GameTurnLoop.tick and effects are kept -/
theorem tickD_other (base n a x) (h : (tick n a x.1).1.step ≠ .cleanup) :
    tickD base n a x = (tick n a x.1, x.2) := by simp [tickD, h]

/-- entering cleanup: every until-end-of-turn effect is over -/
theorem tickD_cleanup_eot (base n a x) (h : (tick n a x.1).1.step = .cleanup) :
    ∀ d ∈ (tickD base n a x).2, d.dur ≠ .eot := by
  simp only [tickD, h, if_true]; exact eot_gone_after_cleanup base x.2 x.1.2

/-- the step position always advances exactly as in the plain loop -/
theorem tickD_pos (base n a x) : (tickD base n a x).1.1 = (tick n a x.1).1 := by
  simp only [tickD]; by_cases h : (tick n a x.1).1.step = .cleanup <;> simp [h]

end CR.Gm
