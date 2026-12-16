import CR.KwVisitLoop
import CR.Airbend
import CR.Choice
/-!
# Three new events on the loop: roll (706/701.52), gift (702.174c), airbend (701.65b) (R31)

R31: `Event.roll pl s r k` (player pl rolled an s-sided die, natural result r; k = 1: a roll to
visit, 701.52a), `Event.gift pl opp` (pl gives a gift to opp, 702.174c), `Event.airbend pl` (pl
airbent one or more objects, 701.65b). Effects emit them through bookkeeping (EffI.book may append
events), the loop collects triggers on every event of the move (GameValidAllP2.trigC), so triggered
abilities on them are ordinary trigger patterns (GPat = GO → Event → Bool) in Rules.abil.
* rollEv / rollEv_run: a die roll through the random input that also logs its event
* visitPat / visit_fires: 702.159a the visit ability is a TRIGGERED ability of each Attraction:
  it triggers on its controller's roll to visit iff the result is lit (closes the GAPS 339 shortcut:
  KwVisitLoop.visitE ran the effects directly)
* visitPat_other_roll: an ordinary roll (k ≠ 1) does not trigger it
* giftE / gift_logged / giftPat: 702.174c "whenever you give a gift" triggers on the gift event
* airbendSE / airbend_logged: 701.65b "whenever a player airbends" triggers on the airbend event,
  once per instruction however many objects (one event)
-/
namespace CR.KwEventsLoop
open CR CR.Gm CR.GameValid CR.RandomLoop CR.KwVisitLoop CR.Airbend

/-- log one event (bookkeeping) -/
def logE (e : Event) : EffI := .book (fun g => { g with evs := g.evs ++ [e] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem logE_run (e : Event) (g : Game) : (logE e).run g = { g with evs := g.evs ++ [e] } := rfl

/-- 706.2 + R31: pl rolls an s-sided die (kind k), the result is the next random input; the roll is logged -/
def rollEv (pl s k : Nat) (then_ : Nat → EffI) : EffI :=
  roll s (fun r => .seq (logE (.roll pl s r k)) (then_ r))

/-- A numbered batch shares its die size and applicable modifiers
with any additional batch required by its results chart. -/
structure NumberedDice where
  sides : Nat
  count : Nat
  modifiers : Game → List Int := fun _ => []

def numberedFaces (dice : NumberedDice) (g : Game) : List Nat :=
  (List.range dice.count).map (fun offset => g.dieO (g.nRand + offset) dice.sides)

private def lowestRolls (results : List Int) : List Nat :=
  (results.zipIdx.filter (fun (result, _) => results.all (fun other => result ≤ other))).map Prod.snd

/-- 706.6: the player chooses a particular die when several are tied
for the lowest result. A missing choice takes the first tied die. -/
def ignoredLowestRoll (g : Game) (player choice : Nat) (results : List Int) : Option Nat :=
  Choice.choosePlayerRef g player choice (lowestRolls results)

theorem ignored_roll_is_lowest (g : Game) (player choice index : Nat) (results : List Int)
    (ignored : ignoredLowestRoll g player choice results = some index) :
    index ∈ lowestRolls results := by
  exact Choice.choosePlayerRef_member g player choice index _ ignored

private def recordNumberedRolls (player : Nat) (dice : NumberedDice) (remaining : List Nat) (g : Game) : Game :=
  { g with nRand := g.nRand + dice.count
           evs := g.evs ++ remaining.map (fun face => .roll player dice.sides face 0) }

private theorem rollNumberedBook (player : Nat) (dice : NumberedDice) (remaining : List Nat) :
    BookOnly (recordNumberedRolls player dice remaining) :=
  fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩

def numberedRemaining (dice : NumberedDice) (player : Nat) (ignoreLowest : Option Nat) (g : Game) :
    List Nat :=
  let faces := numberedFaces dice g
  let shift := Die.total (dice.modifiers g)
  let ignored := ignoreLowest.bind (fun choice =>
    ignoredLowestRoll g player choice (faces.map (fun (face : Nat) => (face : Int) + shift)))
  (faces.zipIdx.filter (fun (_, index) => ignored != some index)).map Prod.fst

/-- 706.3b / 706.4 / 706.6: consume the physical rolls, emit events
for the retained rolls, and give only their results to the same effect. -/
def rollNumbered (dice : NumberedDice) (player : Nat) (ignoreLowest : Option Nat)
    (next : List Int → EffI) : EffI :=
  ReplGame.lookL (numberedRemaining dice player ignoreLowest) fun faces =>
    .look (fun g => ReplGame.i2s (Die.total (dice.modifiers g))) fun sign =>
    .look (fun g => (Die.total (dice.modifiers g)).natAbs) fun amount =>
      .seq (.book (recordNumberedRolls player dice faces) (rollNumberedBook player dice faces))
        (next (faces.map (fun (face : Nat) => (face : Int) + ReplGame.si2 sign amount)))

theorem roll_numbered_run (dice : NumberedDice) (player : Nat) (ignoreLowest : Option Nat)
    (next : List Int → EffI) (g : Game) :
    let faces := numberedRemaining dice player ignoreLowest g
    (rollNumbered dice player ignoreLowest next).run g =
      (next (faces.map (fun (face : Nat) => (face : Int) + Die.total (dice.modifiers g)))).run
        (recordNumberedRolls player dice faces g) := by
  unfold rollNumbered
  rw [ReplGame.lookL_run]
  simp [EffI.run, ReplGame.si2_i2s]

/-- 706.3c: perform another batch using the same dice and re-evaluate
the applicable modifiers on that batch. -/
def rollNumberedAgain (dice : NumberedDice) (player : Nat) (ignoreLowest : Option Nat)
    (between : List Int → EffI) (next : List Int → List Int → EffI) : EffI :=
  rollNumbered dice player ignoreLowest fun first =>
    .seq (between first) (rollNumbered dice player ignoreLowest (next first))

/-- 706.5: exactly two equal results constitute doubles. -/
def rolledDoubles : List Int → Bool
  | [a, b] => a == b
  | _ => false

theorem rolled_doubles_pair (a b : Int) : rolledDoubles [a, b] = true ↔ a = b := by
  simp [rolledDoubles]

def rollForDoubles (dice : NumberedDice) (player : Nat) (use : List Int → EffI)
    (bonus : EffI) : EffI :=
  rollNumbered { dice with count := 2 } player none fun results =>
    .seq (use results) (if rolledDoubles results then bonus else .prims 0 [])

private def tiedRollExample : Game :=
  { objs := [], pls := []
    dieO := fun offset _ => if offset = 1 then 6 else 2
    picks := fun _ => 2 }

example :
    let g := (rollNumbered ⟨6, 3, fun _ => []⟩ 0 (some 7) (fun _ => .prims 0 [])).run tiedRollExample
    (g.nRand, g.evs) = (3, [.roll 0 6 2 0, .roll 0 6 6 0]) := by
  simp only [roll_numbered_run, EffI.run, runPrims]
  decide

example :
    numberedRemaining ⟨6, 3, fun _ => []⟩ 0 (some 7) { tiedRollExample with picks := fun _ => 0 } =
      [6, 2] := by decide

example :
    let g := (rollNumberedAgain ⟨6, 1, fun g => [g.nRand]⟩ 0 none (fun _ => .prims 0 [])
      (fun first second => .book (fun g => { g with evs := g.evs ++ [.ext 0 (first ++ second)] })
        (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩))).run tiedRollExample
    (g.nRand, g.evs) = (2, [.roll 0 6 2 0, .roll 0 6 6 0, .ext 0 [2, 7]]) := by
  simp only [rollNumberedAgain, roll_numbered_run, EffI.run]
  decide

structure RerollModifier where
  applies : Game → Nat → Bool
  acceptKey : Option Nat := none

private def resolveRerolls (g : Game) (player sides orderKey : Nat) (modifiers : List RerollModifier) :
    Nat → Nat → Nat → List Nat → Nat × Nat
  | 0, cursor, face, _ => (cursor, face)
  | fuel + 1, cursor, face, candidates =>
    let eligible := candidates.filter (fun index =>
      modifiers[index]?.any (fun modifier => modifier.applies g face))
    match Choice.choosePlayerRef g player orderKey eligible with
    | none => (cursor, face)
    | some index =>
      let rest := candidates.erase index
      if modifiers[index]?.any (fun modifier =>
          modifier.acceptKey.all (fun key => g.picks (player, key) != 0)) then
        resolveRerolls g player sides (orderKey + 1) modifiers fuel
          (cursor + 1) (g.dieO cursor sides) rest
      else
        resolveRerolls g player sides (orderKey + 1) modifiers fuel cursor face rest

def rerollSnapshot (g : Game) (player sides orderKey : Nat) (modifiers : List RerollModifier) : Nat × Nat :=
  resolveRerolls g player sides orderKey modifiers modifiers.length
    (g.nRand + 1) (face sides g) (List.range modifiers.length)

/-- 706.2b: resolve applicable reroll modifiers in the roller's chosen
order before applying the additive modifiers to the final face. -/
def rollWithChosenRerolls (player sides orderKey : Nat) (rerolls : List RerollModifier)
    (shifts : Game → Nat → List Int) (next : Int → EffI) : EffI :=
  .look (fun g => (rerollSnapshot g player sides orderKey rerolls).1) fun cursor =>
  .look (fun g => (rerollSnapshot g player sides orderKey rerolls).2) fun face =>
  .look (fun g => ReplGame.i2s (Die.total (shifts g face))) fun sign =>
  .look (fun g => (Die.total (shifts g face)).natAbs) fun amount =>
    .seq (.book (fun g => { g with nRand := cursor, evs := g.evs ++ [.roll player sides face 0] })
      (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩))
      (next ((face : Int) + ReplGame.si2 sign amount))

theorem roll_with_chosen_rerolls_run (g : Game) (player sides orderKey : Nat)
    (rerolls : List RerollModifier) (shifts : Game → Nat → List Int) (next : Int → EffI) :
    let (cursor, face) := rerollSnapshot g player sides orderKey rerolls
    (rollWithChosenRerolls player sides orderKey rerolls shifts next).run g =
      (next ((face : Int) + Die.total (shifts g face))).run
        { g with nRand := cursor, evs := g.evs ++ [.roll player sides face 0] } := by
  simp [rollWithChosenRerolls, EffI.run, ReplGame.si2_i2s]

private def offerReroll : RerollModifier := ⟨fun _ _ => true, some 4⟩
private def rerollLow : RerollModifier := ⟨fun _ face => face ≤ 2, none⟩

example : rerollSnapshot { tiedRollExample with picks := fun _ => 1 } 0 6 10
    [offerReroll, rerollLow] = (3, 2) := by decide

example : rerollSnapshot { tiedRollExample with picks := fun _ => 0 } 0 6 10
    [offerReroll, rerollLow] = (2, 6) := by decide

example :
    let g := { tiedRollExample with picks := fun _ => 0 }
    let settled := (rollWithChosenRerolls 0 6 10 [offerReroll, rerollLow]
      (fun _ face => if face = 6 then [3, -1] else [])
      (fun result => logE (.ext 0 [result]))).run g
    settled.evs = [.roll 0 6 6 0, .ext 0 [8]] := by
  simp only [roll_with_chosen_rerolls_run, logE_run]
  decide

/-- 706.7: all die kinds, including the planar die, satisfy a generic roll trigger. -/
def rollPat (whose : GO → Nat → Bool) : GPat := fun source event =>
  match event with
  | .roll roller _ _ _ => whose source roller
  | _ => false

/-- 706.7: numeric comparisons can read numbered dice, including visit dice. -/
def numericRoll (event : Event) : Option Nat :=
  match event with
  | .roll _ _ face kind => if kind = 2 then none else some face
  | _ => none

theorem planar_roll_pattern (whose : GO → Nat → Bool) (source : GO) (player face : Nat) :
    rollPat whose source (.roll player 6 face 2) = whose source player ∧
    numericRoll (.roll player 6 face 2) = none := ⟨rfl, rfl⟩

/-- 701.52a: rolling to visit = a six-sided roll of kind 1 -/
def visitRoll (pl : Nat) (then_ : Nat → EffI) : EffI := rollEv pl 6 1 then_

/-- 702.159a: an Attraction's visit ability triggers on its controller's roll to visit with a lit result -/
def visitPat (lit : GO → List Nat) : GPat := fun o e =>
  match e with
  | .roll pl s r k => onBf o && o.p.ctrl == pl && s == 6 && k == 1 && (lit o).contains r
  | _ => false

/-- THEOREM (702.159a): it triggers exactly for its controller's roll to visit with a lit result -/
theorem visit_fires (lit : GO → List Nat) (o : GO) (pl r : Nat) :
    visitPat lit o (.roll pl 6 r 1) = true ↔ onBf o = true ∧ o.p.ctrl = pl ∧ r ∈ lit o := by
  simp [visitPat, and_assoc]

/-- THEOREM (702.159a): a roll that is not a roll to visit never triggers it -/
theorem visitPat_other_roll (lit : GO → List Nat) (o : GO) (pl s r k : Nat) (hk : k ≠ 1) :
    visitPat lit o (.roll pl s r k) = false := by
  simp [visitPat, hk]

/-- 702.174c: pl gives a gift to opp (the gift's own effect is card data) -/
def giftE (pl opp : Nat) (gift : EffI) : EffI := .seq gift (logE (.gift pl opp))

/-- 702.174c: "whenever you give a gift" on a permanent controlled by pl -/
def giftPat : GPat := fun o e =>
  match e with
  | .gift pl _ => onBf o && o.p.ctrl == pl
  | _ => false

theorem gift_logged (pl opp : Nat) (gift : EffI) (g : Game) :
    ((giftE pl opp gift).run g).evs = (gift.run g).evs ++ [.gift pl opp] := rfl

theorem giftPat_fires (o : GO) (pl opp : Nat) : giftPat o (.gift pl opp) = true ↔ onBf o = true ∧ o.p.ctrl = pl := by
  simp [giftPat]

/-- 701.65a/b: pl airbends spells ts: the stack-side exile requests and ONE airbend event -/
def airbendSE (pl : Nat) (ts : List Nat) : EffI :=
  .seq (.book (fun g => { g with sxo := g.sxo ++ ts.map (fun t => (t, some two)) }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
       (logE (.airbend pl))

theorem airbend_logged (pl : Nat) (ts : List Nat) (g : Game) :
    ((airbendSE pl ts).run g).evs = g.evs ++ [.airbend pl] ∧
    ((airbendSE pl ts).run g).sxo = g.sxo ++ ts.map (fun t => (t, some two)) := ⟨rfl, rfl⟩

end CR.KwEventsLoop
