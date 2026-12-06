/-!
# GAP 234 (708.12 vs 708.10) — OWN CALL (no ruling found locally): reveal = printed card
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
end CR.FDR
