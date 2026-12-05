/-!
# 701.37 monstrosity / 701.46 adapt / 701.39 bolster: "put N +1/+1 counters, if ..."
* monstrosity N: if not monstrous, put N counters and it becomes monstrous (701.37a,b)
* adapt N: if it has no +1/+1 counters, put N (701.46a)
* bolster N: choose a creature you control with the LEAST toughness, put N on it (701.39a)
-/
namespace CR.CtrA

structure C where
  plus : Nat
  monstrous : Bool := false

def monstrosity (n : Nat) (c : C) : C := if c.monstrous then c else { plus := c.plus + n, monstrous := true }
def adapt (n : Nat) (c : C) : C := if c.plus = 0 then { c with plus := n } else c

/-- a second monstrosity does nothing -/
theorem monstrosity_once (n m : Nat) (c : C) : monstrosity m (monstrosity n c) = monstrosity n c := by
  unfold monstrosity; split <;> simp_all

/-- adapt again does nothing while it still has counters -/
theorem adapt_once (n m : Nat) (c : C) (hn : 0 < n) : adapt m (adapt n c) = adapt n c := by
  unfold adapt; split <;> (try split) <;> simp_all <;> omega

/-- adapt after the counters are gone (e.g. counter annihilation 704.5q) works again -/
theorem adapt_again (n : Nat) (c : C) (h : c.plus = 0) : (adapt n c).plus = n := by simp [adapt, h]

/-- bolster target: a creature of least toughness among yours (choice among ties) -/
def bolsterOK (tough : Nat → Int) (yours : List Nat) (t : Nat) : Bool :=
  yours.contains t && yours.all fun x => tough t ≤ tough x

theorem bolster_least (tough : Nat → Int) (yours : List Nat) (t x : Nat) (h : bolsterOK tough yours t = true)
    (hx : x ∈ yours) : tough t ≤ tough x := by
  simp [bolsterOK] at h; exact h.2 x hx

/-- bolster with no creatures: no legal choice, nothing happens -/
theorem bolster_none (tough : Nat → Int) (t : Nat) : bolsterOK tough [] t = false := by simp [bolsterOK]
end CR.CtrA
