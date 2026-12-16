import CR.GameMain
/-!
# 702.35 madness / 702.94 miracle: cast at a moment, for an alternative cost, from where it is
* madness: if discarded, it's exiled instead (replacement); a trigger lets you cast it for the
  madness cost; if you don't, it goes to the graveyard (702.35a)
* miracle: if it's the FIRST card you drew this turn, you may reveal it; a trigger lets you cast
  it for the miracle cost (702.94a); not first => nothing
-/
namespace CR.Mad

inductive Z where | gy | exile | stack | hand
deriving DecidableEq

/-- madness: where the card ends (cast? true => stack) -/
def madness (hasMadness cast : Bool) : Z :=
  if hasMadness then (if cast then .stack else .gy) else .gy

theorem madness_never_stuck (m c : Bool) : madness m c ≠ .exile := by
  unfold madness; split <;> (try split) <;> simp

theorem no_cast_gy (m : Bool) : madness m false = .gy := by cases m <;> rfl

/-- miracle eligibility: draws this turn before it -/
def miracleOK (drawnBefore : Nat) (revealed : Bool) : Bool := drawnBefore == 0 && revealed

theorem second_draw_no (r : Bool) (k : Nat) : miracleOK (k+1) r = false := by simp [miracleOK]
theorem first_draw_ok : miracleOK 0 true = true := rfl
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

def madnessExiledEvent (card : Nat) : Event := .ext 70235 [Int.ofNat card]

/-- Attach this pattern to the exiled card's configured madness slot. -/
def madnessExiledPat : GPat := fun card event =>
  match event with
  | .ext 70235 [id] => card.zone == .exile && id == Int.ofNat card.p.id
  | _ => false

private def recordMadnessExile (start original : Nat) : EffI :=
  .book (fun g =>
    match g.evs[start]? with
    | some (.zone old fresh .hand .exile) =>
      if old == original && (objById g fresh).any (fun o => o.zone == .exile)
      then { g with evs := g.evs ++ [madnessExiledEvent fresh] } else g
    | _ => g)
    (fun g => by
      dsimp only
      split
      · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- Apply a configured madness replacement to this discard instruction.
The trigger event identifies the actual card that arrived in exile. -/
def discardWithMadness (hasMadness : GO → Bool) (player card : Nat) : EffI :=
  .look (fun g => if (findHand g player card).any hasMadness then 1 else 0) fun selected =>
    if selected = 1 then
      .look (fun g => g.evs.length) fun start =>
        .seq (discardEffect player card .exile) (recordMadnessExile start card)
    else discardEffect player card

theorem madnessExiledPat_matches (card : GO) (exiled : card.zone = .exile) :
    madnessExiledPat card (madnessExiledEvent card.p.id) = true := by
  simp [madnessExiledPat, madnessExiledEvent, exiled]

/-- The normal keyword trigger table reads this row from the exiled object. -/
def madnessRow (flag : Nat) : KT where
  flag := flag
  zone := .exile
  pat := fun _ card cost event =>
    if cost < 1024 && madnessExiledPat card event then some card.p.id else none

/-- Resolve the madness trigger by offering the owner a cast at the
configured alternative cost, with the graveyard as the unaccepted destination. -/
def offerMadnessCast (player card : Nat) (cost : Cost) : EffI :=
  .look (fun g => if (objById g card).any (fun o => o.owner == player && o.zone == .exile)
    then 1 else 0) fun present =>
      if present = 1 then offerResolutionCast player card cost (some .graveyard) else .prims 0 []

/-- The decline branch of the madness trigger moves only its own exiled card. -/
def declineMadnessCast (player card : Nat) : EffI :=
  .look (fun g => if (objById g card).any (fun o => o.owner == player && o.zone == .exile)
    then 1 else 0) fun present =>
      if present = 1 then .move card .graveyard else .prims 0 []

theorem declineMadnessCast_missing (g : Game) (player card : Nat) (missing : objById g card = none) :
    (declineMadnessCast player card).run g = g := by
  simp [declineMadnessCast, missing, EffI.run, runPrims]

private def madnessExample : Game :=
  let card : SB.Perm :=
    { id := 1, name := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, kwp := [(260, 0)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 2, kwT := [madnessRow 260] }

#guard
  let effect := discardWithMadness (fun _ => true) 0 1
  let exiled := (CR.ReplGame.replT effect).run madnessExample
  let directlyMoved := (CR.ReplGame.replT (.move 1 .exile)).run madnessExample
  let ordinary := (CR.ReplGame.replT (discardWithMadness (fun _ => false) 0 1)).run madnessExample
  exiled.evs.contains (madnessExiledEvent 2) &&
    (fires (fun _ => []) madnessExample exiled (madnessExiledEvent 2)).length == 1 &&
    (objById ((CR.ReplGame.replT (declineMadnessCast 0 2)).run exiled) 3).any
      (fun o => o.zone == .graveyard) &&
    !directlyMoved.evs.contains (madnessExiledEvent 2) &&
    !ordinary.evs.contains (madnessExiledEvent 2)

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [],
      eff := fun key => if isKT key && !isGT key && ktJ key == 0 then
        declineMadnessCast (ktC key) key.1 else .prims 0 [],
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let before := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls }
  let exiled := (CR.ReplGame.replT (discardWithMadness (fun _ => true) 0 1)).run before
  let waiting := fires rules.abil before exiled (madnessExiledEvent 2)
  let priority : PS :=
    { s := { g := exiled, stack := waiting.map (·.ab) }, active := 0, holder := 1, passes := 1 }
  let c : CS := { ps := priority, pools := [{}, {}] }
  let resolve := (TMove.base .pass).applyT rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
  let after := (resolve c).ps.s.g
  waiting.length == 1 && (objById after 3).any (fun o => o.zone == .graveyard)

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [],
      eff := fun key => if isKT key && !isGT key && ktJ key == 0 then
        offerMadnessCast (ktC key) key.1 ⟨{ r := 1 }, 0, 0, {}⟩ else .prims 0 [],
      cost := fun _ => { colored := { u := 4 }, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let before := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls }
  let exiled := (CR.ReplGame.replT (discardWithMadness (fun _ => true) 0 1)).run before
  let waiting := fires rules.abil before exiled (madnessExiledEvent 2)
  let priority : PS :=
    { s := { g := exiled, stack := waiting.map (·.ab) }, active := 1, holder := 0, passes := 1 }
  let run := lstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false
  let start (mana : Mana) : FC :=
    { pos := ⟨1, 1, .upkeep⟩, cc := { c := { ps := priority, pools := [mana, {}] } } }
  let offer := run (start { r := 1 }) (.m .pass)
  let cast := run offer (.castC 2 0 0 [])
  let unpaid := run (run (start {}) (.m .pass)) (.castC 2 0 0 [])
  let decline := run offer (.m .pass)
  waitF offer && (objById cast.cc.c.ps.s.g 3).any (fun o => o.zone == .stack) &&
    (cast.cc.c.pools.getD 0 {}).r == 0 && !waitF cast &&
    (objById unpaid.cc.c.ps.s.g 2).any (fun o => o.zone == .exile) && waitF unpaid &&
    (objById decline.cc.c.ps.s.g 3).any (fun o => o.zone == .graveyard) &&
    (decline.cc.c.ps.s.g.ext resolutionCastCostTag).isEmpty

end CR.Mad
