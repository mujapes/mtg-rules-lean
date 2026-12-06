/-!
# GAPS 226/238/239: sourceless abilities as ONE class (speed 702.179d, monarch 726.2,
initiative 727.2, rad 729.1 — exceptions to 113.8)
Rule: ability.source = none; its controller is given explicitly by the rule that creates it
(the player the designation/counter belongs to); every source-filtered query ("from a source you
control", "red source", protection's "from ...", LKI of source) is false for it.
-/
namespace CR.Srcless

structure Ab (Obj : Type) where
  source : Option Obj
  ctrl : Nat

/-- any source filter, e.g. "an ability from a source an opponent controls" -/
def fromSource {Obj} (p : Obj → Bool) (a : Ab Obj) : Bool := a.source.any p

theorem never_matches {Obj} (p : Obj → Bool) (c : Nat) : fromSource p ⟨none, c⟩ = false := rfl

/-- "abilities from sources X can't be activated/are countered" never touches them -/
def blocked {Obj} (p : Obj → Bool) (a : Ab Obj) : Bool := fromSource p a
theorem unstoppable_by_source {Obj} (p : Obj → Bool) (c : Nat) : blocked p ⟨none, c⟩ = false := rfl

/-- controller still defined: APNAP placement (603.3b) uses ctrl, not the source -/
theorem ctrl_defined {Obj} (c : Nat) : (⟨none, c⟩ : Ab Obj).ctrl = c := rfl
end CR.Srcless
