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

private def movingRows (g : Game) (component : Nat) : List (List Int) :=
  ((g.ext StickerTrace.tag).filter (fun row => 7 ≤ row.length &&
      StickerTrace.holder g.evs row == (component : Int))).mergeSort
    (fun a b => a.getD 4 0 ≤ b.getD 4 0)

/-- Assign the incoming stickers consecutive timestamps in their old order.
The receiving permanent and the stickers already on it keep their timestamps. -/
def mergeRows (g : Game) (component permanent : Nat) : List (List Int) :=
  let assigned := (movingRows g component).zipIdx
  (g.ext StickerTrace.tag).map fun row =>
    match assigned.find? (fun item => item.1 == row) with
    | none => row
    | some (_, idx) =>
      let moved := adoptRow g.evs component permanent row
      moved.take 4 ++ [Int.ofNat (g.fresh + idx)] ++ moved.drop 5

def merge (zone : Zone) (component permanent : Nat) (g : Game) : Game :=
  if canAdopt g zone component permanent then
    { g with fresh := g.fresh + (movingRows g component).length
             ext := fun t => if t = StickerTrace.tag then mergeRows g component permanent else g.ext t }
  else g

theorem merge_book (zone : Zone) (component permanent : Nat) : BookOnly (merge zone component permanent) := by
  intro g
  unfold merge
  split <;> simp

@[simp] theorem merge_evs (zone : Zone) (component permanent : Nat) (g : Game) :
    (merge zone component permanent g).evs = g.evs := by
  unfold merge
  split <;> rfl

theorem merge_rows (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (merge zone component permanent g).ext StickerTrace.tag = mergeRows g component permanent := by
  simp [merge, legal]

theorem merge_consumes (zone : Zone) (component permanent : Nat) (g : Game)
    (legal : canAdopt g zone component permanent = true) :
    (merge zone component permanent g).fresh = g.fresh + (movingRows g component).length := by
  simp [merge, legal]

end CR.StickerComponent
