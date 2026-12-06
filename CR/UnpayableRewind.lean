/-!
# GAP 28 (118.6 + 601.2h + 734): starting to cast with an unpayable cost is legal; paying is not
General rule: casting is a transaction. Steps 601.2a-g run on a scratch copy of the game;
at 601.2h the cost is paid or the whole transaction is rolled back (734 rewind) to the
saved state. A legal start that can't finish therefore leaves the game unchanged.
-/
namespace CR.UnpayableRewind

structure G where
  mana : Nat
  stackSize : Nat

/-- begin casting (announce, choices, put on stack) then pay `cost` -/
def cast (g : G) (cost : Nat) : G :=
  let started : G := { g with stackSize := g.stackSize + 1 }
  if cost ≤ started.mana then { started with mana := started.mana - cost } else g   -- rewind

theorem unpayable_no_change (g : G) (c : Nat) (h : g.mana < c) : cast g c = g := by
  simp [cast]; omega

theorem payable_on_stack (g : G) (c : Nat) (h : c ≤ g.mana) :
    (cast g c).stackSize = g.stackSize + 1 := by
  simp [cast, h]

end CR.UnpayableRewind
