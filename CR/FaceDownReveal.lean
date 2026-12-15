import CR.GameMove

/-!
# 708.12 and 708.10: characteristics read from a reveal
708.12 ignores "any continuous effects"; copy effects (layer 1, 613.2) are continuous effects, so a
revealed face-down permanent shows its PRINTED card even if it became a copy (708.10). The copied
values matter only if it is TURNED face up (708.10 last sentence), which is a different action.
-/
namespace CR.FDR

structure Perm (C : Type) where
  printed : C
  copyOf : Option C        -- 708.10 copy effect, if any
  faceDown : C             -- 708.2 face-down characteristics (2/2, nameless, ...)

/-- what the game sees while face down -/
def seen {C} (p : Perm C) : C := p.faceDown
/-- 708.12: info from a reveal ignores every continuous effect, copy included -/
def revealed {C} (p : Perm C) : C := p.printed
/-- 708.10: turning face up uses the copied values if it became a copy -/
def turnedUp {C} (p : Perm C) : C := p.copyOf.getD p.printed

theorem reveal_ignores_copy {C} (p : Perm C) (c : C) : revealed { p with copyOf := some c } = p.printed := rfl
theorem turn_up_uses_copy {C} (p : Perm C) (c : C) : turnedUp { p with copyOf := some c } = c := rfl
theorem face_down_same {C} (p : Perm C) (c : C) : seen { p with copyOf := some c } = seen p := rfl
open CR CR.Gm

/-- An effect revealing a face-down permanent reads the permanent's
underlying face. Layer-one copy effects retain that face in `GO.cvo`.
Later layers and counters are not consulted by this reader. -/
def revealedFace (g : Game) (id : Nat) : Option SB.Perm := do
  let o ← findBf g id
  if downNow g o.p.id then some (o.cvo.getD o.p).printed else none

theorem revealedFace_uses_own_face (g : Game) (id : Nat) (o : GO) (original : SB.Perm)
    (present : findBf g id = some o) (down : downNow g o.p.id = true)
    (copied : o.cvo = some original) :
    revealedFace g id = some original.printed := by
  simp [revealedFace, present, down, copied]

theorem revealedFace_requires_face_down (g : Game) (id : Nat) (o : GO)
    (present : findBf g id = some o) (up : downNow g o.p.id = false) :
    revealedFace g id = none := by
  simp [revealedFace, present, up]

end CR.FDR
