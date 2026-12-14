import CR.ExtStore
import CR.StickerTrace

namespace CR.StickerComponent
open CR CR.Gm CR.GameValid

/-- Keep the printed effect, timestamp, and any name insertion data as the
component's sticker becomes a sticker on the containing permanent. -/
def adoptRow (events : List Event) (component permanent : Nat) (row : List Int) : List Int :=
  if StickerTrace.holder events row == (component : Int) then
    StickerTrace.rebase events.length (permanent : Int) row
  else row

theorem adoptRow_holder (events : List Event) (component permanent : Nat)
    (owner id kind old timestamp a b : Int) (metadata : List Int)
    (held : StickerTrace.holder events (owner :: id :: kind :: old :: timestamp :: a :: b :: metadata) =
      (component : Int)) :
    let row := adoptRow events component permanent (owner :: id :: kind :: old :: timestamp :: a :: b :: metadata)
    StickerTrace.holder events row = (permanent : Int) ∧ row[4]? = some timestamp := by
  simp [adoptRow, held]
  simp [StickerTrace.holder, StickerTrace.rebase]

def canAdopt (g : Game) (zone : Zone) (component permanent : Nat) : Bool :=
  component != permanent &&
    g.objs.any (fun o => o.p.id == component && o.zone == zone) &&
    g.objs.any (fun o => o.p.id == permanent && onBf o)

def adopt (zone : Zone) (component permanent : Nat) (g : Game) : Game :=
  if canAdopt g zone component permanent then
    { g with ext := fun tag => if tag = StickerTrace.tag then
        (g.ext tag).map (adoptRow g.evs component permanent)
      else g.ext tag }
  else g

theorem adopt_book (zone : Zone) (component permanent : Nat) : BookOnly (adopt zone component permanent) := by
  intro g
  unfold adopt
  split <;> simp

@[simp] theorem adopt_evs (zone : Zone) (component permanent : Nat) (g : Game) :
    (adopt zone component permanent g).evs = g.evs := by
  unfold adopt
  split <;> rfl

@[simp] theorem adopt_fresh (zone : Zone) (component permanent : Nat) (g : Game) :
    (adopt zone component permanent g).fresh = g.fresh := by
  unfold adopt
  split <;> rfl

theorem adopt_rows (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (adopt zone component permanent g).ext StickerTrace.tag =
      (g.ext StickerTrace.tag).map (adoptRow g.evs component permanent) := by
  simp [adopt, legal]

private def canRestampMain (row : List Int) : Bool :=
  let kind := row.getD 2 0
  let version := row.getD 8 0
  (kind != 1 || 2 ≤ version) && (kind != 2 || 1 ≤ version)

private def movingRows (g : Game) (component permanent : Nat) (both : Bool) : List (List Int) :=
  ((g.ext StickerTrace.tag).filter (fun row =>
    let current := StickerTrace.holder g.evs row
    7 ≤ row.length && (current == (component : Int) ||
      (both && current == (permanent : Int) && canRestampMain row)))).mergeSort
    (fun a b => a.getD 4 0 ≤ b.getD 4 0)

private def replaceTimestamps (g : Game) (permanent : Nat)
    (selected : List (List Int)) : List (List Int) :=
  let assigned := selected.zipIdx
  (g.ext StickerTrace.tag).map fun row =>
    match assigned.find? (fun item => item.1 == row) with
    | none => row
    | some (_, idx) =>
      let moved := StickerTrace.rebase g.evs.length (permanent : Int) row
      moved.take 4 ++ [Int.ofNat (g.fresh + idx)] ++ moved.drop 5

/-- Assign consecutive timestamps in the old order. Merge stamps incoming
stickers. Meld stamps the stickers of both cards together. -/
def joinedRows (g : Game) (component permanent : Nat) (both : Bool) : List (List Int) :=
  replaceTimestamps g permanent (movingRows g component permanent both)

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


def mergeRows (g : Game) (component permanent : Nat) : List (List Int) :=
  joinedRows g component permanent false

def join (both : Bool) (zone : Zone) (component permanent : Nat) (g : Game) : Game :=
  if canAdopt g zone component permanent then
    { g with fresh := g.fresh + (movingRows g component permanent both).length
             ext := fun t => if t = StickerTrace.tag then joinedRows g component permanent both else g.ext t }
  else g

def merge (zone : Zone) (component permanent : Nat) (g : Game) : Game :=
  join false zone component permanent g

theorem join_book (both : Bool) (zone : Zone) (component permanent : Nat) :
    BookOnly (join both zone component permanent) := by
  intro g
  unfold join
  split <;> simp

theorem merge_book (zone : Zone) (component permanent : Nat) : BookOnly (merge zone component permanent) :=
  join_book false zone component permanent

@[simp] theorem merge_evs (zone : Zone) (component permanent : Nat) (g : Game) :
    (merge zone component permanent g).evs = g.evs := by
  unfold merge join
  split <;> rfl

theorem join_rows (both : Bool) (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (join both zone component permanent g).ext StickerTrace.tag = joinedRows g component permanent both := by
  simp [join, legal]

theorem merge_rows (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (merge zone component permanent g).ext StickerTrace.tag = mergeRows g component permanent :=
  join_rows false zone component permanent g legal

theorem join_consumes (both : Bool) (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (join both zone component permanent g).fresh = g.fresh + (movingRows g component permanent both).length := by
  simp [join, legal]

theorem merge_consumes (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (merge zone component permanent g).fresh = g.fresh + (movingRows g component permanent false).length :=
  join_consumes false zone component permanent g legal

end CR.StickerComponent
