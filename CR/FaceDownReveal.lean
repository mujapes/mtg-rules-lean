import CR.RevealLoop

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
open CR CR.Gm CR.GameValid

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

/-- Reveal a permanent selected by a resolving instruction. The continuation
uses the underlying face after the public reveal event has been recorded. -/
def revealPermanent (source : Nat) (instruction : SB.Perm → EffI) : EffI :=
  .lookToken (fun g => revealedFace g source) fun profile =>
    match profile with
    | none => .prims source []
    | some face => .seq
        (.book (fun g => RevealLoop.revealInPlace g source) (RevealLoop.revealInPlace_book source))
        (instruction face)

theorem revealPermanent_run (g : Game) (source : Nat) (instruction : SB.Perm → EffI) (face : SB.Perm)
    (found : revealedFace g source = some face) :
    (revealPermanent source instruction).run g =
      (instruction face).run (RevealLoop.revealInPlace g source) := by
  simp [revealPermanent, EffI.run, found]

theorem revealPermanent_absent (g : Game) (source : Nat) (instruction : SB.Perm → EffI)
    (missing : revealedFace g source = none) :
    (revealPermanent source instruction).run g = g := by
  simp [revealPermanent, EffI.run, missing, runPrims]

#guard
  let printed : SB.Perm :=
    { id := 1, name := 7, ctrl := 0, tough := 3, damage := 0, dt := false, legend := false }
  let copied := { printed with name := 8, tough := 6, plus := 5 }
  let card : GO := { zone := .battlefield, p := copied, cvo := some printed }
  let game : Game := { objs := [card], pls := [], fresh := 2, down := [(1, ((2, 2), 0))] }
  let instruction (face : SB.Perm) := EffI.tap 1 (face.name == 7 && face.tough == 3)
  let revealed := (revealPermanent 1 instruction).run game
  let again := (revealPermanent 1 instruction).run revealed
  let up := { game with down := [] }
  (findBf revealed 1).any (fun o => o.p.tapped && o.p.name == 8) &&
    downNow revealed 1 && (revealed.ext RevealLoop.revTag).contains [1, 0, 7] &&
    again.evs == [.ext RevealLoop.revTag [1], .tap 1 true, .ext RevealLoop.revTag [1]] &&
    !((findBf ((revealPermanent 1 instruction).run up) 1).any (·.p.tapped))

end CR.FDR
