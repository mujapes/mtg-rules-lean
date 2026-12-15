import CR.GameCards
import CR.GameMove

namespace CR.Gm

/-- Public mark for a card revealed to activate forecast. -/
def forecastRevealTag : Nat := 146

end CR.Gm

namespace CR.Visibility
open CR CR.Gm

/-- Source identity, ability instance, and access mode. Mode zero reveals
the top card to all players. Mode one lets the controller look at it. -/
def topVisibilityTag : Nat := 122

def topVisibilityRow (source name ability : Nat) (everyone : Bool) : List Int :=
  [Int.ofNat source, Int.ofNat name, Int.ofNat ability, if everyone then 0 else 1]

def topAccess (g : Game) (viewer owner : Nat) : Bool :=
  (g.ext topVisibilityTag).any fun
    | [source, name, ability, mode] =>
      0 ≤ source && 0 ≤ name && 0 ≤ ability && (mode == 0 || (mode == 1 && viewer == owner)) &&
        (findBf g source.toNat).any (fun o =>
          let now := UNow.uNow g.tbase g o o.p.id
          let key := (name.toNat, ability.toNat)
          !(g.out.any (·.1 == o.p.id)) && now.ctrl == owner &&
            ((now.abP == some key.1 && !now.abX.contains key) || now.abG.contains key))
    | _ => false

def observedTop (g : Game) (viewer owner : Nat) : Option GO :=
  if topAccess g viewer owner then
    g.objs.find? (isZ .library owner)
  else none

def topFace (g : Game) (viewer owner : Nat) : Option Nat :=
  ((observedTop g viewer owner).filter fun o => !downNow g o.p.id).map (·.p.name)

def topVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  o.zone == .library && !downNow g o.p.id &&
    ((observedTop g viewer o.owner).any (fun top => top.p.id == o.p.id))

def forecastVisible (g : Game) (o : GO) : Bool :=
  o.zone == .hand && (g.ext forecastRevealTag).any fun
    | [id, began] => id == (o.p.id : Int) && !((g.evs.drop began.toNat).any fun
        | .begin step _ => step != 1
        | _ => false)
    | _ => false


end CR.Visibility
