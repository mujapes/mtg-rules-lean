/-!
# 702.98 unleash / 702.68 frenzy
* unleash: you may have it enter with a +1/+1 counter; it can't block as long as it has a +1/+1
  counter on it (from ANY source, and only while it has one)
* frenzy N: whenever it attacks and isn't blocked, it gets +N/+0 until end of turn
-/
namespace CR.Unl

def canBlock (unleash : Bool) (plus : Nat) : Bool := !unleash || plus == 0

theorem with_counter_no (p : Nat) (h : 0 < p) : canBlock true p = false := by simp [canBlock]; omega
/-- counter removed (e.g. 704.5q annihilation): blocks again -/
theorem counter_gone : canBlock true 0 = true := rfl
theorem not_unleash (p : Nat) : canBlock false p = true := rfl

def frenzy (n : Nat) (blocked : Bool) : Nat := if blocked then 0 else n
theorem frenzy_blocked (n : Nat) : frenzy n true = 0 := rfl
end CR.Unl
