/-!
# GAP 39 (202.3b vs 707.2): mana value is not a function of copiable values alone
A transformed DFC's back face uses its FRONT face's mana value (202.3b);
a copy of that back face has only the back face's values -> MV 0.
General rule: MV = if the object is a transformed DFC card itself, front-face MV,
else MV of its own mana cost. "Is the physical DFC" is per-object data, not copiable.
-/
namespace CR.MVSource

structure Obj where
  ownCostMV : Nat         -- from copiable mana cost (back faces: 0)
  dfcFrontMV : Option Nat -- some m iff this object IS a transformed DFC (not copiable)

def mv (o : Obj) : Nat := o.dfcFrontMV.getD o.ownCostMV

def copyOf (o : Obj) : Obj := ⟨o.ownCostMV, none⟩

theorem original_front (m : Nat) : mv ⟨0, some m⟩ = m := rfl
theorem copy_zero (m : Nat) : mv (copyOf ⟨0, some m⟩) = 0 := rfl
theorem differ (m : Nat) (h : m ≠ 0) : mv ⟨0, some m⟩ ≠ mv (copyOf ⟨0, some m⟩) := by
  simp [mv, copyOf, h]

end CR.MVSource
