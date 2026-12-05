/-!
# sacrifice-a-creature keywords
* 702.110 exploit: when it enters, you may sacrifice a creature (itself allowed); "when it exploits
  a creature" abilities trigger only on a sacrifice made by THIS exploit
* 702.153 casualty N: optional additional cost, sacrifice a creature with power ≥ N; if paid,
  copy the spell (the copy is not cast, 707.10)
-/
namespace CR.Sac

/-- exploit choice: none or one of your creatures (including itself) -/
def exploitOK (yours : List Nat) (self : Nat) (c : Option Nat) : Bool :=
  match c with | none => true | some x => x == self || yours.contains x

theorem exploit_self (y : List Nat) (s : Nat) : exploitOK y s (some s) = true := by simp [exploitOK]
theorem exploit_decline (y : List Nat) (s : Nat) : exploitOK y s none = true := rfl

/-- casualty: number of copies made (0 or 1) given the sacrificed creature's power (LKI) -/
def casualty (n : Nat) (sac : Option Int) : Nat := match sac with | some p => if (n : Int) ≤ p then 1 else 0 | none => 0

theorem casualty_small (n : Nat) (p : Int) (h : p < n) : casualty n (some p) = 0 := by
  simp [casualty]; omega
theorem casualty_paid (n : Nat) (p : Int) (h : (n : Int) ≤ p) : casualty n (some p) = 1 := by simp [casualty, h]
theorem casualty_none (n : Nat) : casualty n none = 0 := rfl
end CR.Sac
