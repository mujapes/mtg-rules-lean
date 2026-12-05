import CR.CostMod
/-!
# 709 split cards and 712 double-faced cards, as one "which face(s) count" rule

* 709.4b/c outside the stack a split card has BOTH halves: mana costs added, both types/abilities
* 709.3  on the stack only the half being cast (709.4d fused: both)
* 712.8  a DFC has only its up face's characteristics (front unless transformed/converted, or
         the face chosen when casting a modal DFC)
* 701.27f/701.28c transforming/converting: same object, effects keep applying (no zone change)
`Face χ` = the card's faces (one, two halves, or front/back); `view` picks what counts now.
-/
namespace CR
variable {χ : Type}

inductive Card (χ : Type) where
  | single (a : χ)
  | split (l r : χ)
  | dfc (front back : χ)

/-- which part is "up": for split cards on the stack: left/right/fused; for DFCs: front/back -/
inductive Up where | first | second | both

/-- 709.4 / 712.8: the characteristics that count, given how to combine two halves -/
def faceView (comb : χ → χ → χ) (onStack : Bool) (up : Up) : Card χ → χ
  | .single a => a
  | .split l r => if !onStack then comb l r else
      match up with | .first => l | .second => r | .both => comb l r
  | .dfc f b => match up with | .second => b | _ => f

def flip : Up → Up | .first => .second | .second => .first | .both => .both

/-- 709.4b: a split card off the stack always has both halves (whatever was chosen) -/
theorem split_offstack (comb : χ → χ → χ) (up : Up) (l r : χ) : faceView comb false up (.split l r) = comb l r := by
  simp [faceView]

/-- 709.4d: a fused split spell is both halves, like off the stack -/
theorem fused_both (comb : χ → χ → χ) (l r : χ) : faceView comb true .both (.split l r) = faceView comb false .first (.split l r) := by
  simp [faceView]

/-- 701.27/701.28: transforming twice returns to the same face -/
theorem flip_flip (u : Up) (h : u ≠ .both) : flip (flip u) = u := by
  cases u <;> simp_all [flip]

/-- 712.8: a DFC shows exactly one face; transforming switches it -/
theorem dfc_flip (comb : χ → χ → χ) (s : Bool) (f b : χ) :
    faceView comb s (flip .first) (.dfc f b) = b ∧ faceView comb s (flip .second) (.dfc f b) = f := by
  simp [faceView, flip]

/-- 709.4b on costs: a split card's mana value off the stack = sum of both halves' -/
theorem split_cost (l r : Cost) :
    faceView Cost.add false .first (.split l r) = l.add r := by simp [faceView]

end CR
