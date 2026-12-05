import CR.GameLand
/-!
# Timing keywords: 702.8 flash
702.8a: a spell with flash may be cast any time its controller could cast an instant.
Sorcery-speed data for casting = card type says sorcery-speed AND no flash.
-/
namespace CR.Gm
open CR

def sorcF (sorc flash : Nat → Bool) (n : Nat) : Bool := sorc n && !flash n

/-- 702.8a: with flash, the 307.1/601.3 timing check always passes. -/
theorem flash_any_time (sorc flash : Nat → Bool) (n : Nat) (hf : flash n = true) (m own empty : Bool) :
    mayCast (sorcF sorc flash n) m own empty = true := by
  simp [mayCast, sorcF, hf]

/-- Without flash the timing is unchanged. -/
theorem no_flash_same (sorc flash : Nat → Bool) (n : Nat) (hf : flash n = false) :
    sorcF sorc flash n = sorc n := by simp [sorcF, hf]

end CR.Gm
