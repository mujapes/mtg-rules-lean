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

/-- Once a sticker has a different holder, the cached effect for its old
object cannot supply the sticker's effect on the new holder. The layer pass
reads the sticker from the recorded move history. -/
def canRestampAt (row : List Int) (holder : Int) : Bool :=
  canRestampMain row || holder != row.getD 3 (-1)

theorem canRestampAt_moved (row : List Int) (holder : Int) (moved : holder ≠ row.getD 3 (-1)) :
    canRestampAt row holder = true := by
  change holder ≠ row[3]?.getD (-1) at moved
  simp [canRestampAt, moved]

def replaceTimestamps (g : Game) (permanent : Nat)
    (selected : List (List Int)) : List (List Int) :=
  let assigned := selected.zipIdx
  (g.ext StickerTrace.tag).map fun row =>
    match assigned.find? (fun item => item.1 == row) with
    | none => row
    | some (_, idx) =>
      let moved := if StickerTrace.holder g.evs row == (permanent : Int) then row
        else StickerTrace.rebase g.evs.length (permanent : Int) row
      moved.take 4 ++ [Int.ofNat (g.fresh + idx)] ++ moved.drop 5

private def renewingRows (g : Game) (permanent : Nat) : List (List Int) :=
  ((g.ext StickerTrace.tag).filter (fun row =>
    7 ≤ row.length && StickerTrace.holder g.evs row == (permanent : Int) &&
      canRestampAt row (permanent : Int))).mergeSort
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

/-- A selected move renews stickers only when its source and destination keep them.
A hidden source has no stickers available to carry over. -/
def renewSelected (query : GO → Bool) (z : Zone) (before moved : Game) : Game :=
  let stamped := if StickerTrace.keepsStickers z &&
      (before.objs.find? query).any (fun o => StickerTrace.keepsStickers o.zone) then
    renewMoved before moved
  else moved
  { moved with fresh := stamped.fresh, ext := stamped.ext }

@[simp] theorem renewSelected_objs (query : GO → Bool) (z : Zone) (before moved : Game) :
    (renewSelected query z before moved).objs = moved.objs := rfl

@[simp] theorem renewSelected_evs (query : GO → Bool) (z : Zone) (before moved : Game) :
    (renewSelected query z before moved).evs = moved.evs := rfl

@[simp] theorem renewSelected_same (query : GO → Bool) (z : Zone) (before moved : Game)
    (same : moved.fresh = before.fresh) : renewSelected query z before moved = moved := by
  unfold renewSelected
  split
  · rw [renewMoved_same _ _ same]
  · rfl

theorem renewSelected_fresh_le (query : GO → Bool) (z : Zone) (before moved : Game) :
    moved.fresh ≤ (renewSelected query z before moved).fresh := by
  unfold renewSelected
  split
  · exact renewMoved_fresh_le _ _
  · exact Nat.le_refl _

theorem renewSelected_public (query : GO → Bool) (z : Zone) (before moved : Game)
    (source : (before.objs.find? query).any (fun o => StickerTrace.keepsStickers o.zone) = true)
    (dest : StickerTrace.keepsStickers z = true) :
    renewSelected query z before moved = renewMoved before moved := by
  unfold renewSelected
  rw [if_pos (by simp [source, dest])]
  rfl

theorem renewSelected_hidden_dest (query : GO → Bool) (z : Zone) (before moved : Game)
    (hidden : StickerTrace.keepsStickers z = false) :
    renewSelected query z before moved = moved := by
  simp [renewSelected, hidden]

theorem renewSelected_hidden_source (query : GO → Bool) (z : Zone) (before moved : Game)
    (hidden : ∀ o, query o = true → StickerTrace.keepsStickers o.zone = false) :
    renewSelected query z before moved = moved := by
  have source : (before.objs.find? query).any (fun o => StickerTrace.keepsStickers o.zone) = false := by
    cases found : before.objs.find? query with
    | none => rfl
    | some o => exact hidden o (List.find?_some found)
  simp [renewSelected, source]

theorem renewSelected_ext_other (query : GO → Bool) (z : Zone) (before moved : Game)
    (tag : Nat) (other : tag ≠ StickerTrace.tag) :
    (renewSelected query z before moved).ext tag = moved.ext tag := by
  unfold renewSelected
  split
  · exact renewMoved_ext_other _ _ _ other
  · rfl

end CR.StickerClock
