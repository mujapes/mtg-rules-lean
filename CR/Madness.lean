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

/-- Attach this pattern to the exiled card's configured madness slot. -/
def madnessExiledPat (flag costKey : Nat) : GPat := fun card event =>
  match event with
  | .ext tag [id, keyword, selected] =>
    tag == madnessExiledEventTag && card.zone == .exile && id == Int.ofNat card.p.id &&
      keyword == Int.ofNat flag && selected == Int.ofNat costKey
  | _ => false

private def recordMadnessExile (start original flag costKey : Nat) : EffI :=
  .book (recordMadnessExileAt start original flag costKey)
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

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

def discardWithRegisteredMadness (player card : Nat) : EffI :=
  ReplGame.registeredDiscard player card

theorem discardWithRegisteredMadness_no_option (g : Game) (player card : Nat)
    (ordinary : madnessDiscardOptions g player card = [])
    (noReveal : ReplGame.hiddenDiscardReveal g card = none) :
    (discardWithRegisteredMadness player card).run g = (discardEffect player card).run g := by
  simp [discardWithRegisteredMadness, ReplGame.registeredDiscard, ReplGame.withDiscardReveal_none _ _ _ noReveal,
    EffI.run, chooseMadnessDiscard, ordinary]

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

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card : GO :=
    { zone := .hand, owner := 0, p :=
      { id := 1, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
        legend := false, creatureOrBattle := true, ctype := 1 <<< SB.CT.creature } }
  let price : Cost := { colored := { r := 1 }, generic := 1 }
  let initial : Game := { pls := [player, player], objs := [card], fresh := 2 }
  let offered := (offerHandResolutionCast 0 1 price).run initial
  let wrongOwner := (offerHandResolutionCast 1 1 price).run initial
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := { u := 4 }, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let priority : PS := { s := { g := offered }, active := 1, holder := 0, passes := 0 }
  let start (mana : Mana) : FC :=
    { pos := ⟨1, 1, .upkeep⟩, cc := { c := { pools := [mana, {}], ps := priority } } }
  let run := lstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false
  let cast := run (start { r := 1, c := 1 }) (.castC 1 0 0 [])
  let unpaid := run (start { c := 2 }) (.castC 1 0 0 [])
  let declined := run (start { r := 1, c := 1 }) (.m .pass)
  let declineGame := declined.cc.c.ps.s.g
  wrongOwner.fcast.isEmpty && (objById cast.cc.c.ps.s.g 2).any (·.zone == .stack) &&
    (cast.cc.c.pools.getD 0 {}).total == 0 && waitF unpaid &&
    (findHand declineGame 0 1).isSome && (resolutionCastCostOf declineGame 0 1).isNone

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
    { table := ⟨2, by decide⟩, abil := fun _ => [fun anchor event =>
        match event with
        | .zone _ entered .exile .battlefield => anchor.p.id == entered && anchor.zone == .battlefield
        | _ => false], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := { u := 4 }, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let unconfigured := { madnessExample with
    pls := madnessExample.pls ++ madnessExample.pls,
    kwT := [{ flag := 260, zone := .exile, pat := fun _ _ _ _ => none }],
    objs := madnessExample.objs.map fun o =>
      { o with p := { o.p with kwp := o.p.kwp ++ [(260, 1)], ctype := 1 <<< SB.CT.creature } } }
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
    let battlefieldRows :=
      [[-1, 0, 6, 2, 5, 3, 2, 2, 0, -1, 1],
       [-1, 0, 6, 2, 5, 2, 7, 0, 0, -1, 1]]
    let battlefieldExt tag := if tag = ReplGame.rTag then battlefieldRows else g.ext tag
    let battlefield := { g with ext := battlefieldExt }
    let declineToBattlefield := run
      { offer with cc := { offer.cc with c := setGame battlefield offer.cc.c } } (.m .pass)
    let entered := declineToBattlefield.cc.c.ps.s.g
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
      (objById entered 3).any (fun o => o.zone == .battlefield && o.p.tapped) &&
      (declineToBattlefield.cc.c.ps.s.stack.head?).any (fun key => key.1 == 3 && !isSpell key) &&
      (entered.ext ReplGame.rTag).isEmpty &&
      (entered.ext resolutionCastCostTag).isEmpty &&
      (objById (followup.run after) 4).any (fun o => o.zone == .exile)

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false, maxHand := fun _ _ => some 0 }
  let before := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls, kwT := [] }
  (configureMadness rules before 260 (fun _ => ⟨{}, 0, 0, {}⟩)).any fun (r, prepared) =>
    let start (g : Game) : FC :=
      { pos := ⟨0, 0, .cleanup⟩, cc := { c := { pools := [{}, {}], ps := {
        s := { g := g }, active := 0, holder := 0, passes := 0, stepDone := true } } } }
    let discard (s : FC) (ids : List Nat) := discStep r (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} s (.discard ids)
    let run (g : Game) := discard (start g) [1]
    let replacement := [-1, 0, 6, 1, 1, 3, 2, 6, 0, -1, 1]
    let competing := { prepared with ext := fun tag =>
      if tag = ReplGame.rTag then [replacement] else prepared.ext tag }
    let picks (slot : Nat) (key : Nat × Nat) : Nat :=
      if key = (0, madnessDiscardChoiceKey 1) then 1
      else if key = (0, ReplGame.rKey + competing.evs.length) then slot else 0
    let redirected := run { competing with picks := picks 0 }
    let exiled := run { competing with picks := picks 1 }
    let win := exiled.cc.c.ps.s
    let other := redirected.cc.c.ps.s
    let second := prepared.objs.map fun o => { o with p := { o.p with id := 2, kwp := [] } }
    let twoCards := { prepared with objs := prepared.objs ++ second, fresh := 3 }
    let firstBatch := run twoCards
    let completed := discard firstBatch [2]
    (objById win.g 2).any (fun o => o.zone == .exile) &&
      win.g.evs.contains (madnessExiledEvent 2 260 1) &&
      win.stack.map (fun key => (key.1, ktP key)) == [(2, 1)] &&
      exiled.again && !exiled.cc.c.ps.stepDone &&
      (objById other.g 2).any (fun o => o.zone == .command) &&
      other.stack.isEmpty && !other.g.evs.contains (madnessExiledEvent 2 260 1) &&
      (other.g.ext ReplGame.rTag).isEmpty &&
      firstBatch.cc.c.ps.stepDone && firstBatch.cc.c.ps.s.stack.isEmpty &&
      firstBatch.cc.c.ps.s.pend.length == 1 &&
      completed.again && completed.cc.c.ps.s.stack.map (·.1) == [3]

#guard
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let before := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls, kwT := [] }
  (configureMadness rules before 260 (fun _ => ⟨{}, 0, 0, {}⟩)).any fun (_, prepared) =>
    let pay (g : Game) (parts : List WPart) := wpay 0 0 parts g {} [1]
    let prohibitInExile := [-1, 0, 6, 1, 1, 5, 11, 0, 0, -1, 1]
    let prohibited := { prepared with ext := fun tag =>
      if tag = ReplGame.rTag then [prohibitInExile] else prepared.ext tag }
    let successful := (pay prepared [.discard]).any fun (after, _) =>
      (objById after 2).any (fun o => o.zone == .exile) &&
      (fires (fun _ => []) prepared after (madnessExiledEvent 2 260 0)).length == 1 &&
      after.evs.contains (madnessExiledEvent 2 260 0)
    let entryRows :=
      [[-1, 0, 6, 1, 1, 5, 2, 2, 0, -1, 1],
       [-1, 0, 6, 1, 1, 2, 7, 0, 0, -1, 1],
       [-1, 0, 6, 1, 1, 2, 8, 2, 0, -1, 1]]
    let entryExt tag := if tag = ReplGame.rTag then entryRows else prepared.ext tag
    let entered := pay { prepared with ext := entryExt } [.discard]
    let shownExt tag := if tag = ReplGame.rTag then
      [[-1, 0, 6, 1, 1, 3, Int.ofNat ReplGame.revealRedirectAct, 0, 0, -1, 1]] else prepared.ext tag
    let shown := pay { prepared with ext := shownExt } [.discard]
    successful && shown.any (fun (after, _) =>
      (objById after 2).any (fun o => o.zone == .library) && after.rvl.contains (2, none)) && (pay prepared [.discard, .life 21]).isNone &&
      (pay prohibited [.discard]).isNone &&
      entered.any (fun (after, _) =>
        (objById after 2).any (fun o => o.zone == .battlefield && o.p.tapped && o.p.plus == 2) &&
          (after.ext ReplGame.rTag).isEmpty && !after.evs.contains (madnessExiledEvent 2 260 0))

#guard
  let zero : Cost := ⟨{}, 0, 0, {}⟩
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => zero, sorc := fun _ => true,
      ab := fun _ => [{ mana := zero, discC := true }, { mana := zero, zk := 2, forecast := true }], mab := fun _ => [], main := true }
  let base := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls, kwT := [] }
  (configureMadness rules base 260 (fun _ => zero)).any fun (r, prepared) =>
    let activate (slot : Nat) (g : Game) :=
      let start : FC := { pos := ⟨0, 1, .upkeep⟩, cc := { c :=
        { ps := { s := { g := g }, active := 0, holder := 0, passes := 0 }, pools := [{}, {}] } } }
      (lstep r (fun _ => none) (fun _ => none) (fun _ => .graveyard)
        (fun _ => []) (fun _ _ => true) {} false start (.m (.act 0 1 slot))).cc.c.ps.s
    let run := activate 0
    let replace (row : List Int) :=
      { prepared with ext := fun tag => if tag = ReplGame.rTag then [row] else prepared.ext tag }
    let competing := replace [-1, 0, 6, 1, 1, 3, 2, 6, 0, -1, 1]
    let redirected := run competing
    let forecast := activate 1 competing
    let shown := run (replace [-1, 0, 6, 1, 1, 3, Int.ofNat ReplGame.revealRedirectAct, 0, 0, -1, 1])
    let exiled := run { competing with picks := fun key =>
      if key = (0, ReplGame.rKey + competing.evs.length) then 1 else 0 }
    let entryRows :=
      [[-1, 0, 6, 1, 1, 5, 2, 2, 0, -1, 1],
       [-1, 0, 6, 1, 1, 2, 7, 0, 0, -1, 1],
       [-1, 0, 6, 1, 1, 2, 8, 2, 0, -1, 1]]
    let entryExt tag := if tag = ReplGame.rTag then entryRows else prepared.ext tag
    let permanent := prepared.objs.map fun o =>
      { o with p := { o.p with ctype := 1 <<< SB.CT.creature, tough := 2 } }
    let entered := run { prepared with ext := entryExt, objs := permanent }
    let cancelled := run (replace [-1, 0, 6, 1, 1, 3, 0, 0, 0, -1, 1])
    let prohibited := run (replace [-1, 0, 6, 1, 1, 5, 11, 0, 0, -1, 1])
    (objById shown.g 2).any (fun o => o.zone == .library) &&
      shown.g.rvl.contains (2, none) && (shown.g.ext ReplGame.rTag).isEmpty &&
      (findHand forecast.g 0 1).isSome && forecast.stack == [(1, 3)] &&
      forecast.g.ext ReplGame.rTag == competing.ext ReplGame.rTag &&
      (objById redirected.g 2).any (fun o => o.zone == .command) &&
      !redirected.g.evs.contains (madnessExiledEvent 2 260 0) &&
      redirected.stack == [(1, 1)] && (redirected.g.ext ReplGame.rTag).isEmpty &&
      (objById exiled.g 2).any (fun o => o.zone == .exile) &&
      exiled.g.evs.contains (madnessExiledEvent 2 260 0) &&
      (exiled.stack.head?).any (fun key => key.1 == 2 && isKT key) &&
      (objById entered.g 2).any (fun o => o.zone == .battlefield && o.p.tapped && o.p.plus == 2) &&
      entered.stack == [(1, 1)] && (entered.g.ext ReplGame.rTag).isEmpty &&
      !entered.g.evs.contains (madnessExiledEvent 2 260 0) &&
      cancelled.stack == [(1, 1)] && (cancelled.g.ext ReplGame.rTag).isEmpty &&
      (findHand cancelled.g 0 1).isSome &&
      prohibited.stack.isEmpty && (findHand prohibited.g 0 1).isSome

#guard
  let zero : Cost := ⟨{}, 0, 0, {}⟩
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [fun anchor event =>
        match event with
        | .zone _ entrant .hand .battlefield => anchor.p.id == entrant && anchor.zone == .battlefield
        | _ => false],
      eff := fun _ => .prims 0 [], cost := fun _ => zero, sorc := fun _ => true,
      ab := fun _ => [], mab := fun _ => [], main := false, maxHand := fun _ _ => some 0 }
  let objects := madnessExample.objs.map fun o =>
    { o with p := { o.p with kwp := [], ctype := 1 <<< SB.CT.creature, tough := 2 } }
  let g := { madnessExample with pls := madnessExample.pls ++ madnessExample.pls, kwT := [], objs := objects }
  let rows (replacement : List (List Int)) :=
    { g with ext := fun tag => if tag = ReplGame.rTag then replacement else g.ext tag }
  let redirected := rows [[-1, 0, 6, 1, 1, 3, 2, 2, 0, -1, 1],
    [-1, 0, 6, 1, 1, 2, 7, 0, 0, -1, 1]]
  let cancelled := rows [[-1, 0, 6, 1, 1, 3, 0, 0, 0, -1, 1]]
  let start (g : Game) : FC :=
    { pos := ⟨0, 0, .cleanup⟩, cc := { c := { pools := [{}, {}], ps :=
      { s := { g := g }, active := 0, holder := 0, passes := 0, stepDone := true } } } }
  let discard (state : FC) (ids : List Nat) :=
    discStep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} state (.discard ids)
  let completed := discard (start redirected) [1]
  let incomplete := discard (start cancelled) [1]
  let second := objects.map fun o => { o with p := { o.p with id := 2 } }
  let firstBatch := discard (start { redirected with objs := objects ++ second, fresh := 3 }) [1]
  let secondBatch := discard firstBatch [2]
  let after := completed.cc.c.ps.s
  let waiting := incomplete.cc.c.ps.s
  let special := specialDiscardG redirected 0 1
  let shown := rows [[-1, 0, 6, 1, 1, 3, Int.ofNat ReplGame.revealRedirectAct, 0, 0, -1, 1]]
  let revealed := (discard (start shown) [1]).cc.c.ps.s.g
  (objById revealed 2).any (fun o => o.zone == .library) &&
    revealed.rvl.contains (2, none) && (specialDiscardG shown 0 1).rvl.contains (2, none) &&
    (objById after.g 2).any (fun o => o.zone == .battlefield && o.p.tapped) &&
    (after.stack.head?).any (fun key => key.1 == 2 && !isSpell key) &&
    completed.again && (after.g.ext ReplGame.rTag).isEmpty &&
    (findHand waiting.g 0 1).isSome && waiting.g.evs == g.evs &&
    incomplete.cc.c.ps.stepDone && (waiting.g.ext ReplGame.rTag).isEmpty &&
    firstBatch.cc.c.ps.stepDone && firstBatch.cc.c.ps.s.stack.isEmpty &&
    firstBatch.cc.c.ps.s.pend.length == 1 && secondBatch.again &&
    secondBatch.cc.c.ps.s.stack.map (·.1) == [3] &&
    (objById special 2).any (fun o => o.zone == .battlefield && o.p.tapped)

end CR.Mad
