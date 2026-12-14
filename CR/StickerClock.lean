import CR.Game
import CR.StickerTrace

namespace CR.StickerClock
open CR CR.Gm

/-- Older ability and power/toughness rows can have effects stored
independently. Only records read directly by the layer pass are renewable. -/
def canRestampMain (row : List Int) : Bool :=
  let kind := row.getD 2 0
  let version := row.getD 8 0
  (kind != 1 || 2 ≤ version) && (kind != 2 || 1 ≤ version)

def replaceTimestamps (g : Game) (permanent : Nat)
    (selected : List (List Int)) : List (List Int) :=
  let assigned := selected.zipIdx
  (g.ext StickerTrace.tag).map fun row =>
    match assigned.find? (fun item => item.1 == row) with
    | none => row
    | some (_, idx) =>
      let moved := StickerTrace.rebase g.evs.length (permanent : Int) row
      moved.take 4 ++ [Int.ofNat (g.fresh + idx)] ++ moved.drop 5

private def renewingRows (g : Game) (permanent : Nat) : List (List Int) :=
  ((g.ext StickerTrace.tag).filter (fun row =>
    7 ≤ row.length && StickerTrace.holder g.evs row == (permanent : Int) && canRestampMain row)).mergeSort
    (fun a b => a.getD 4 0 ≤ b.getD 4 0)

/-- After a permanent receives a timestamp, renew the timestamps of the
stickers whose effects are read directly from their records. -/
def renew (g : Game) (permanent : Nat) : Game :=
  let rows := renewingRows g permanent
  { g with fresh := g.fresh + rows.length
           ext := fun t => if t = StickerTrace.tag then replaceTimestamps g permanent rows else g.ext t }

theorem renew_fresh_le (g : Game) (permanent : Nat) : g.fresh ≤ (renew g permanent).fresh :=
  Nat.le_add_right _ _


def renewMany : Game → List Nat → Game
  | g, [] => g
  | g, permanent :: rest => renewMany (renew g permanent) rest

theorem renewMany_fresh_le (g : Game) (permanents : List Nat) :
    g.fresh ≤ (renewMany g permanents).fresh := by
  induction permanents generalizing g with
  | nil => exact Nat.le_refl _
  | cons i rest ih => exact Nat.le_trans (renew_fresh_le g i) (ih (renew g i))

theorem renew_ext_other (g : Game) (i tag : Nat) (other : tag ≠ StickerTrace.tag) :
    (renew g i).ext tag = g.ext tag := by simp [renew, other]

theorem renewMany_ext_other (g : Game) (ids : List Nat) (tag : Nat)
    (other : tag ≠ StickerTrace.tag) :
    (renewMany g ids).ext tag = g.ext tag := by
  induction ids generalizing g with
  | nil => rfl
  | cons i ids ih => exact (ih (renew g i)).trans (renew_ext_other g i tag other)

/-- A single-object move assigns the pre-move counter to its new object.
Advance the sticker clock only when the move made a new object. -/
def renewMoved (before moved : Game) : Game :=
  let stamped := if moved.fresh = before.fresh then moved else renew moved before.fresh
  { moved with fresh := stamped.fresh, ext := stamped.ext }

@[simp] theorem renewMoved_same (before moved : Game) (same : moved.fresh = before.fresh) :
    renewMoved before moved = moved := by
  unfold renewMoved
  rw [if_pos same]

theorem renewMoved_fresh_le (before moved : Game) :
    moved.fresh ≤ (renewMoved before moved).fresh := by
  unfold renewMoved
  split
  · exact Nat.le_refl _
  · exact renew_fresh_le _ _

theorem renewMoved_ext_other (before moved : Game) (tag : Nat) (other : tag ≠ StickerTrace.tag) :
    (renewMoved before moved).ext tag = moved.ext tag := by
  unfold renewMoved
  split
  · rfl
  · exact renew_ext_other _ _ _ other

end CR.StickerClock
