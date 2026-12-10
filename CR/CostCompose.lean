import CR.Casting
/-!
# How keyword costs compose with a spell's cost (R33 breadth: 601.2b/601.2f-h as the keywords use them)

* additional costs paid per choice: 702.120a escalate (one per mode beyond the first), 702.56a
  replicate (any number of times; one copy per payment), 702.42a entwine (all modes for one extra
  cost), 702.33f/702.33g/702.33h kicker with several kicker costs (each linked to its own ability;
  a kicked-only part with an illegal target does nothing, the rest still happens);
* alternative costs (one at most, 601.2b; 702.152a blitz, 702.109a dash, 702.74a evoke, 702.146a
  disturb, 702.103a bestow, 702.160a prototype, 702.35b madness, 702.62d suspend, 702.88b rebound,
  702.187b mayhem, 702.194a teamwork) replace the mana cost, additional costs are added on top;
* 702.1a: "[keyword] cost" means only the keyword's variable part (the amount `kwCost` below).
Generic costs are added as numbers here (the loop's Cost addition is componentwise, Casting.Mana).
-/
namespace CR.CostCompose
open CR

/-- the total: the mana cost or the chosen alternative cost, plus every additional cost paid -/
def total (mana : Nat) (alt : Option Nat) (adds : List Nat) : Nat := alt.getD mana + adds.sum

/-- 702.120a escalate: modes m ≥ 1 chosen, cost c per mode beyond the first -/
def escalate (c m : Nat) : Nat := c * (m - 1)

/-- 702.56a replicate: paid k times = k copies -/
def replicateCopies (k : Nat) : Nat := k

/-- 702.42a entwine: all modes for one extra cost, else the printed number of modes -/
def entwineModes (paid : Bool) (all printed : Nat) : Nat := if paid then all else printed

/-- 702.33f: each kicker cost i paid is recorded separately; ability i asks only for its own -/
def kickedWith (paid : List Nat) (i : Nat) : Bool := paid.contains i

theorem total_alt (mana a : Nat) (adds : List Nat) : total mana (some a) adds = a + adds.sum := rfl
theorem total_none (mana : Nat) (adds : List Nat) : total mana none adds = mana + adds.sum := rfl
/-- THEOREM (601.2f): each additional cost adds its own amount -/
theorem total_add (mana : Nat) (alt : Option Nat) (adds : List Nat) (x : Nat) :
    total mana alt (x :: adds) = total mana alt adds + x := by simp [total]; omega
theorem escalate_one (c : Nat) : escalate c 1 = 0 := by simp [escalate]
theorem escalate_succ (c m : Nat) (h : 1 ≤ m) : escalate c (m + 1) = escalate c m + c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [escalate, Nat.mul_succ]
theorem entwine_all (all printed : Nat) : entwineModes true all printed = all := rfl
theorem kicked_other (paid : List Nat) (i j : Nat) (h : kickedWith paid i = true) (hj : j ∉ paid) :
    kickedWith paid j = false := by simp [kickedWith, hj]
theorem kicked_own (paid : List Nat) (i : Nat) (h : i ∈ paid) : kickedWith paid i = true := by simp [kickedWith, h]

/-- 702.33g/702.194c: a "kicked/teamwork only" part with an illegal target does nothing; the other parts
still happen (608.2b per part) -/
def partsDone (kicked : Bool) (partOK : List (Bool × Bool)) : List Bool :=
  partOK.map fun (onlyKicked, legal) => (!onlyKicked || kicked) && legal

theorem parts_independent (k : Bool) (a : Bool × Bool) (l : List (Bool × Bool)) :
    partsDone k (a :: l) = ((!a.1 || k) && a.2) :: partsDone k l := rfl

end CR.CostCompose
