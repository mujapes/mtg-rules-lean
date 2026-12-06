/-!
# GAP 184 (702.62a, 702.62c): suspend is a special action from hand allowed only when you
"could begin to cast" the card: same timing + prohibition checks as casting, evaluated
hypothetically (no cost paid). Haste lasts "until you lose control of the spell or the
permanent it becomes": one control-continuity flag spanning both objects.
-/
namespace CR.Suspend

structure Ctx where
  sorceryTiming : Bool   -- main phase, empty stack, your priority
  instantTiming : Bool   -- you have priority
  prohibited    : Bool   -- some effect says you can't cast it

def couldBeginCast (instantSpeed : Bool) (c : Ctx) : Bool :=
  !c.prohibited && (if instantSpeed then c.instantTiming else c.sorceryTiming)

def canSuspend (inHand instantSpeed : Bool) (c : Ctx) : Bool := inHand && couldBeginCast instantSpeed c

theorem suspend_respects_prohibition (h i : Bool) (c : Ctx) (hp : c.prohibited = true) :
    canSuspend h i c = false := by simp [canSuspend, couldBeginCast, hp]

theorem suspend_sorcery_timing (c : Ctx) (ht : c.sorceryTiming = false) : canSuspend true false c = false := by
  simp [canSuspend, couldBeginCast, ht]

/-- control history across the spell then the permanent: haste holds iff controller never changed -/
def hasteHolds (you : Nat) (ctrlHistory : List Nat) : Bool := ctrlHistory.all (· == you)

theorem haste_lost (you other : Nat) (h : other ≠ you) (pre post : List Nat) :
    hasteHolds you (pre ++ other :: post) = false := by
  simp [hasteHolds, List.all_eq_false]; intro _ e; exact absurd e h

end CR.Suspend
