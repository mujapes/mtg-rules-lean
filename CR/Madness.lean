import CR.ZoneFind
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

def madnessExiledEvent (card flag costKey : Nat) : Event :=
  .ext madnessExiledEventTag [Int.ofNat card, Int.ofNat flag, Int.ofNat costKey]

/-- Attach this pattern to the exiled card's configured madness slot. -/
def madnessExiledPat (flag costKey : Nat) : GPat := fun card event =>
  match event with
  | .ext tag [id, keyword, selected] =>
    tag == madnessExiledEventTag && card.zone == .exile && id == Int.ofNat card.p.id &&
      keyword == Int.ofNat flag && selected == Int.ofNat costKey
  | _ => false

private def recordMadnessExile (start original flag costKey : Nat) : EffI :=
  .book (fun g =>
    match (g.evs.drop start).find? (fun event => match event with
          | .zone old _ .hand .exile => old == original
          | _ => false) with
    | some (.zone _ fresh .hand .exile) =>
      if (objById g fresh).any (fun o => o.zone == .exile)
      then { g with evs := g.evs ++ [madnessExiledEvent fresh flag costKey] } else g
    | _ => g)
    (fun g => by
      dsimp only
      split
      · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- Apply a configured madness replacement to this discard instruction.
The trigger event identifies the actual card that arrived in exile. -/
def discardWithMadness (player card flag : Nat) (selected : Option Nat) : EffI :=
  match selected with
  | none => discardEffect player card
  | some costKey =>
    .look (fun g => if costKey < 1024 &&
        (findHand g player card).any (fun o => (kwP6 g o).contains (flag, costKey))
      then 1 else 0) fun available =>
        if available = 1 then
          .look (fun g => g.evs.length) fun start =>
            .seq (discardEffect player card .exile) (recordMadnessExile start card flag costKey)
        else discardEffect player card

theorem madnessExiledPat_matches (flag costKey : Nat) (card : GO) (exiled : card.zone = .exile) :
    madnessExiledPat flag costKey card (madnessExiledEvent card.p.id flag costKey) = true := by
  simp [madnessExiledPat, madnessExiledEvent, exiled]

theorem madnessExiledPat_skips_other_cost (flag chosen other : Nat) (card : GO)
    (distinct : chosen ≠ other) :
    madnessExiledPat flag other card (madnessExiledEvent card.p.id flag chosen) = false := by
  simp [madnessExiledPat, madnessExiledEvent]
  omega

/-- The normal keyword trigger table reads this row from the exiled object. -/
def madnessRow (flag : Nat) : KT where
  flag := flag
  zone := .exile
  pat := fun _ card cost event =>
    if cost < 1024 && madnessExiledPat flag cost card event then some card.p.id else none

/-- Resolve the madness trigger by offering the owner a cast at the
configured alternative cost, with the graveyard as the unaccepted destination. -/
def offerMadnessCast (player card : Nat) (cost : Cost) (variableSymbols : Nat := 0) : EffI :=
  .look (fun g => if (objById g card).any (fun o => o.owner == player && o.zone == .exile)
    then 1 else 0) fun present =>
      if present = 1 then offerResolutionCast player card cost (some .graveyard) variableSymbols else .prims 0 []

def madnessFlagsTag : Nat := 208

private def registeredMadnessSlot (g : Game) (flag : Nat) : Option Nat :=
  (g.ext madnessFlagsTag).findSome? fun
    | [registered, index] =>
      if registered == Int.ofNat flag && 0 ≤ index &&
          (g.kwT[index.toNat]?).any (fun row => row.flag == flag && row.zone == .exile)
      then some index.toNat else none
    | _ => none

/-- A discard uses the affected player's choice only when several live
registered madness instances are available. The first is the default. -/
def madnessDiscardChoiceKey (card : Nat) : Nat := 2 ^ 61 + card

def madnessDiscardOptions (g : Game) (player card : Nat) : List (Nat × Nat) :=
  match findHand g player card with
  | none => []
  | some o => ((kwP6 g o).filter fun (flag, key) =>
      key < 1024 && (registeredMadnessSlot g flag).isSome).eraseDups

def discardWithRegisteredMadness (player card : Nat) : EffI :=
  ReplGame.lookL (fun g =>
    let options := madnessDiscardOptions g player card
    let choice := (options[g.picks (player, madnessDiscardChoiceKey card)]?).or options.head?
    choice.toList.flatMap fun (flag, cost) => [flag, cost]) fun
    | [flag, cost] => discardWithMadness player card flag (some cost)
    | _ => discardEffect player card

theorem discardWithRegisteredMadness_no_option (g : Game) (player card : Nat)
    (ordinary : madnessDiscardOptions g player card = []) :
    (discardWithRegisteredMadness player card).run g = (discardEffect player card).run g := by
  simp [discardWithRegisteredMadness, ReplGame.lookL_run, ordinary]

/-- Install the exile trigger and dispatch its selected keyword parameter to
the card data's alternative-cost table. -/
def configureMadness (rules : Rules) (g : Game) (flag : Nat) (cost : Nat → Cost)
    (variableSymbols : Nat → Nat := fun _ => 0) : Option (Rules × Game) :=
  let installed := registeredMadnessSlot g flag
  let index := installed.getD g.kwT.length
  let effect := fun key =>
    if isKT key && !isGT key && ktJ key == index then
      offerMadnessCast (ktC key) key.1 (cost (ktP key)) (variableSymbols (ktP key))
    else rules.eff key
  if index < 64 ∧ rules.table.n ≤ 64 then
    let rows := if installed.isSome then g.kwT else g.kwT ++ [madnessRow flag]
    let ext := fun tag => if tag = madnessFlagsTag && installed.isNone then
      g.ext tag ++ [[Int.ofNat flag, Int.ofNat index]] else g.ext tag
    some ({ rules with eff := effect }, { g with kwT := rows, ext })
  else none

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
    { id := 1, name := 1, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, kwp := [(260, 0), (260, 1)] }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 2, kwT := [madnessRow 260] }

#guard
  let effect := discardWithMadness 0 1 260 (some 0)
  let exiled := (CR.ReplGame.replT effect).run madnessExample
  let directlyMoved := (CR.ReplGame.replT (.move 1 .exile)).run madnessExample
  let ordinary := (CR.ReplGame.replT (discardWithMadness 0 1 260 (some 2))).run madnessExample
  exiled.evs.contains (madnessExiledEvent 2 260 0) &&
    (fires (fun _ => []) madnessExample exiled (madnessExiledEvent 2 260 0)).length == 1 &&
    (objById ((CR.ReplGame.replT (declineMadnessCast 0 2)).run exiled) 3).any
      (fun o => o.zone == .graveyard) &&
    !directlyMoved.evs.contains (madnessExiledEvent 2 260 0) &&
    !ordinary.evs.contains (madnessExiledEvent 2 260 0)

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [],
      eff := fun key => if isKT key && !isGT key && ktJ key == 0 then
        declineMadnessCast (ktC key) key.1 else .prims 0 [],
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let before := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls }
  let exiled := (CR.ReplGame.replT (discardWithMadness 0 1 260 (some 0))).run before
  let waiting := fires rules.abil before exiled (madnessExiledEvent 2 260 0)
  let priority : PS :=
    { s := { g := exiled, stack := waiting.map (·.ab) }, active := 0, holder := 1, passes := 1 }
  let c : CS := { ps := priority, pools := [{}, {}] }
  let resolve := (TMove.base .pass).applyT rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
  let after := (resolve c).ps.s.g
  waiting.length == 1 && (objById after 3).any (fun o => o.zone == .graveyard)

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := { u := 4 }, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let unconfigured := { madnessExample with
    pls := madnessExample.pls ++ madnessExample.pls,
    kwT := [{ flag := 260, zone := .exile, pat := fun _ _ _ _ => none }],
    objs := madnessExample.objs.map fun o => { o with p := { o.p with kwp := o.p.kwp ++ [(260, 1)] } } }
  let price (key : Nat) : Cost := ⟨{ r := key + 1 }, 0, 0, {}⟩
  let configured := (configureMadness rules unconfigured 260 price (fun key => key)).bind fun (r, g) =>
    configureMadness r g 260 price (fun key => key)
  configured.any fun (rules, prepared) =>
    let before := { prepared with picks := fun key => if key = (0, madnessDiscardChoiceKey 1) then 1 else 0 }
    let exiled := (CR.ReplGame.replT (discardWithRegisteredMadness 0 1)).run before
    let waiting := fires rules.abil before exiled (madnessExiledEvent 2 260 1)
    let priority : PS :=
      { s := { g := exiled, stack := waiting.map (·.ab) }, active := 1, holder := 0, passes := 1 }
    let run := lstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false
    let start (mana : Mana) : FC :=
      { pos := ⟨1, 1, .upkeep⟩, cc := { c := { ps := priority, pools := [mana, {}] } } }
    let offer := run (start { r := 2, c := 1 }) (.m .pass)
    let cast := run offer (.castC 2 0 1 [])
    let unpaid := run (run (start { r := 2 }) (.m .pass)) (.castC 2 0 1 [])
    let decline := run offer (.m .pass)
    let g := offer.cc.c.ps.s.g
    let replacement := [-1, 0, 6, 2, 5, 3, 2, 6, 0, -1, 1]
    let redirected := { g with ext := fun tag =>
      if tag = ReplGame.rTag then [replacement] else g.ext tag }
    let declineRedirected := run { offer with cc := { offer.cc with c := setGame redirected offer.cc.c } }
      (.m .pass)
    let after := declineRedirected.cc.c.ps.s.g
    let events := after.evs.drop g.evs.length
    let followup := CR.ReplGame.replT
      (CR.ZoneFind.withMadnessPublicSuccessor 2 events (fun id => .move id .exile))
    before.kwT.length == 2 && madnessDiscardOptions before 0 1 == [(260, 0), (260, 1)] &&
      waiting.map (fun w => (ktJ w.ab, ktP w.ab)) == [(1, 1)] && waitF offer &&
      (objById cast.cc.c.ps.s.g 3).any (fun o => o.zone == .stack) &&
      (cast.cc.c.pools.getD 0 {}).total == 0 && !waitF cast &&
      (objById unpaid.cc.c.ps.s.g 2).any (fun o => o.zone == .exile) && waitF unpaid &&
      (objById decline.cc.c.ps.s.g 3).any (fun o => o.zone == .graveyard) &&
      (decline.cc.c.ps.s.g.ext resolutionCastCostTag).isEmpty &&
      (objById after 3).any (fun o => o.zone == .command) &&
      (after.ext ReplGame.rTag).isEmpty &&
      (objById (followup.run after) 4).any (fun o => o.zone == .exile)

end CR.Mad
