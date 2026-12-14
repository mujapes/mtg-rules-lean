import CR.ExtStore
import CR.StickerTrace

namespace CR.StickerComponent
open CR CR.Gm CR.GameValid

/-- Keep the printed effect, timestamp, and any name insertion data as the
component's sticker becomes a sticker on the containing permanent. -/
def adoptRow (events : List Event) (component permanent : Nat) (row : List Int) : List Int :=
  match row with
  | owner :: id :: kind :: _ :: timestamp :: a :: b :: metadata =>
    if StickerTrace.holder events row == (component : Int) then
      [owner, id, kind, (permanent : Int), timestamp, a, b, (events.length : Int), 2] ++ metadata.drop 2
    else row
  | _ => row

theorem adoptRow_holder (events : List Event) (component permanent : Nat)
    (owner id kind old timestamp a b : Int) (metadata : List Int)
    (held : StickerTrace.holder events (owner :: id :: kind :: old :: timestamp :: a :: b :: metadata) =
      (component : Int)) :
    let row := adoptRow events component permanent (owner :: id :: kind :: old :: timestamp :: a :: b :: metadata)
    StickerTrace.holder events row = (permanent : Int) ∧ row[4]? = some timestamp := by
  simp [adoptRow, held]
  simp [StickerTrace.holder]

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

end CR.StickerComponent
