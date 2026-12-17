import CR.GameValidP3
import CR.ReplGame
import CR.CardWords
/-!
# 607 linked abilities on the real Game (GAPS 306, R13)

R13 puts the ledger of CR.Linked into the `Game` (`Game.links : Linked.Ledger`). The first ability of
a pair writes it with `record` (a bookkeeping effect, `EffI.book`), the second reads it through
the general reading constructor `EffI.look`; so every theorem of CR.Linked (607.1 only the first
ability's own records, 607.3 each exiled card, 607.4/607.5 pairs apart, 607.5a undefined = nothing)
is now a statement about the ledger the game loop keeps.
* 400.7: records are keyed by object id; an object that changes zones is a new object with a new
  id (GameMove gives it `fresh`), so the new object's pairs start empty (`fresh_no_links`, under the
  invariant that no record names an id not yet issued).
-/
namespace CR.LinkedLoop
open CR CR.Gm CR.GameValid

/-- 607.2: the first ability of pair p of object o did v (exiled card v, made object v, chose v) -/
def record (o : Nat) (p : Linked.Pair) (v : Nat) : EffI :=
  .book (fun g => { g with links := Linked.record g.links o p v }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- what the second ability of pair p of object o may refer to now -/
def refsG (o : Nat) (p : Linked.Pair) (g : Game) : List Nat := Linked.refs g.links o p

/-- 607.3: the second ability does k to EACH thing the first recorded (oldest first) -/
def eachRef (o : Nat) (p : Linked.Pair) (k : Nat → EffI) : EffI :=
  .look (fun g => (refsG o p g).length) (fun n =>
    (List.range n).foldr (fun i e => .seq (.look (fun g => (refsG o p g).getD i 0) k) e) (.prims 0 []))

/-- 607.2d/f: the second ability uses the value chosen (the latest one); undefined = does nothing (607.5a) -/
def useChosen (o : Nat) (p : Linked.Pair) (k : Nat → EffI) : EffI :=
  .look (fun g => (refsG o p g).length) (fun n => if n = 0 then .prims 0 [] else
    .look (fun g => ((refsG o p g).getLast?).getD 0) k)

def linkedBattlefieldArrival (card start : Nat) (g : Game) : Option Nat :=
  (g.evs.drop start).findSome? fun
    | .zone old arrived _ .battlefield =>
      if old == card && (findBf g arrived).isSome then some arrived else none
    | _ => none

private def recordSourceLinks (source slot : Nat) (ids : List Nat) (g : Game) : Game :=
  { g with links := ids.foldl (fun links id => Linked.record links id (.printed slot) source) g.links }

private def withSourceLinks (source slot : Nat) (cursor : Game → Nat)
    (arrivals : Nat → Game → List Nat) (effect : EffI) : EffI :=
  .look cursor fun start => .seq effect
    (.book (fun g => recordSourceLinks source slot (arrivals start g) g)
      (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

/-- 607.1d: a permanent put onto the battlefield by a linked ability
records the source's identity in its designated printed pair. -/
def moveWithSourceLink (card source slot : Nat) : EffI :=
  withSourceLinks source slot (fun g => g.evs.length)
    (fun start g => (linkedBattlefieldArrival card start g).toList) (.move card .battlefield)

private def linkedTokenArrivals (start : Nat) (g : Game) : List Nat :=
  (g.evs.drop start).filterMap fun
    | .created id => if (findBf g id).any (·.token) then some id else none
    | _ => none

/-- Every token actually created by the instruction, including tokens
added by a replacement, receives the link to its source. -/
def tokenWithSourceLinks (source slot : Nat) (profile : SB.Perm) : EffI :=
  withSourceLinks source slot (fun g => g.evs.length) linkedTokenArrivals (.token profile)

private def linkedEmblemArrival (player id : Nat) (g : Game) : List Nat :=
  if id < g.fresh && (objById g id).any (fun o => o.emblem && o.zone == .command && o.owner == player)
  then [id] else []

def emblemWithSourceLink (source slot player : Nat) : EffI :=
  withSourceLinks source slot Game.fresh (linkedEmblemArrival player) (.emblem player)

/-- The entrant's linked ability reads the configured pair of the
specific source that created it or put it onto the battlefield. -/
def useSourceChoice (entrant linkSlot : Nat) (sourcePair : Linked.Pair) (use : Nat → EffI) : EffI :=
  useChosen entrant (.printed linkSlot) fun source => useChosen source sourcePair use

theorem moveWithSourceLink_redirected (card source slot : Nat) (g : Game)
    (noArrival : linkedBattlefieldArrival card g.evs.length
      ((ReplGame.replT (.move card .battlefield)).run g) = none) :
    (ReplGame.replT (moveWithSourceLink card source slot)).run g =
      (ReplGame.replT (.move card .battlefield)).run g := by
  let after := (ReplGame.replT (.move card .battlefield)).run g
  change recordSourceLinks source slot (linkedBattlefieldArrival card g.evs.length after).toList after = after
  rw [noArrival]
  rfl

theorem moveWithSourceLink_arrived (card source slot entered : Nat) (g : Game)
    (arrival : linkedBattlefieldArrival card g.evs.length
      ((ReplGame.replT (.move card .battlefield)).run g) = some entered) :
    (ReplGame.replT (moveWithSourceLink card source slot)).run g =
      (record entered (.printed slot) source).run (ReplGame.replT (.move card .battlefield) |>.run g) := by
  let after := (ReplGame.replT (.move card .battlefield)).run g
  change recordSourceLinks source slot (linkedBattlefieldArrival card g.evs.length after).toList after = _
  rw [arrival]
  rfl

/-- 607.2e: read a piece of information once, during the first linked
ability's resolution, and record it for its partner. -/
def note (o : Nat) (p : Linked.Pair) (read : Game → Nat) : EffI :=
  .look read (record o p)

/-- 607.2f: choose from at least two identified words and store the chosen
word's identifier under this printed pair. The choice index is private
to this instruction and is not what the linked ability reads. -/
def chooseWord (o slot player key first second : Nat) (rest : List Nat := []) : EffI :=
  let words := first :: second :: rest
  .choose player key false 0 words.length (fun _ _ => true) fun index =>
    record o (.printed slot) (words.getD index first)

/-- 205.3e: subtype options come from the configured subtype catalog
and must belong to the requested card type. The effect receives one subtype. -/
def subtypeChoices (catalog : List Nat) (cardType : Nat) (typeOf : Nat → Option Nat) : List Nat :=
  (catalog.filter fun subtype => typeOf subtype == some cardType).eraseDups

theorem subtypeChoices_mem (catalog : List Nat) (cardType subtype : Nat)
    (typeOf : Nat → Option Nat) :
    subtype ∈ subtypeChoices catalog cardType typeOf ↔
      subtype ∈ catalog ∧ typeOf subtype = some cardType := by
  simp [subtypeChoices, List.mem_filter]

def withSubtypeChoice (catalog : List Nat) (cardType : Nat) (typeOf : Nat → Option Nat)
    (player key : Nat) (next : Nat → EffI) : EffI :=
  let choices := subtypeChoices catalog cardType typeOf
  .choose player key false 0 choices.length (fun _ _ => true) fun index =>
    match choices[index]? with
    | none => .prims 0 []
    | some subtype => next subtype

def chooseLinkedSubtype (catalog : List Nat) (cardType : Nat) (typeOf : Nat → Option Nat)
    (source slot player key : Nat) : EffI :=
  withSubtypeChoice catalog cardType typeOf player key (record source (.printed slot))

theorem linkedSubtypeChoice_run (catalog : List Nat) (cardType : Nat) (typeOf : Nat → Option Nat)
    (source slot player key : Nat) (g : Game) :
    let choices := subtypeChoices catalog cardType typeOf
    let index := pickC g player key false 0 choices.length (fun _ _ => true)
    (chooseLinkedSubtype catalog cardType typeOf source slot player key).run g =
      match choices[index]? with
      | none => g
      | some subtype => (record source (.printed slot) subtype).run g := by
  dsimp only [chooseLinkedSubtype, withSubtypeChoice, EffI.run]
  split <;> rfl

theorem subtypeChoice_selected_known (catalog : List Nat) (cardType : Nat) (typeOf : Nat → Option Nat)
    (g : Game) (player key subtype : Nat)
    (selected : let choices := subtypeChoices catalog cardType typeOf
      choices[pickC g player key false 0 choices.length (fun _ _ => true)]? = some subtype) :
    subtype ∈ catalog ∧ typeOf subtype = some cardType := by
  exact (subtypeChoices_mem catalog cardType subtype typeOf).mp (List.mem_of_getElem? selected)

#guard
  let g : Game := { objs := [], pls := [], fresh := 1, picks := fun _ => 1 }
  let typeOf := fun subtype => if subtype == 9 then some SB.CT.land else some SB.CT.creature
  let choose := chooseLinkedSubtype [9, 4, 5, 4] SB.CT.creature typeOf 0 1 0 0
  let empty := chooseLinkedSubtype [9] SB.CT.creature typeOf 0 1 0 0
  Linked.chosen (choose.run g).links 0 (.printed 1) == some 5 &&
    (Linked.chosen (empty.run g).links 0 (.printed 1)).isNone

/-- 607.2m: when an effect puts a permanent onto the battlefield
with an anchor choice, record the choice on its new identity. A move
that is prevented or sent elsewhere creates no anchor choice. -/
def chooseAnchorEntry (source slot key first second : Nat) : EffI :=
  .bind (ReplGame.replT (.move source .battlefield)) fun permanent =>
    .look (fun g => ((findBf g permanent).map (fun o => o.p.ctrl + 1)).getD 0) fun
    | 0 => .prims 0 []
    | controller + 1 => chooseWord permanent slot controller key first second

def anchorChosen (g : Game) (o slot word : Nat) : Bool :=
  Linked.chosen g.links o (.printed slot) == some word

/-- The configured activation slot functions only with its linked
anchor choice. All other slot numbers keep their original meaning. -/
def withAnchorActivations (R : Rules) (anchor : Nat → Nat → Option (Nat × Nat)) : Rules :=
  { R with actWhen := fun o index pos g =>
      R.actWhen o index pos g && (anchor (l1 g o.p).name index).all fun (slot, word) =>
        anchorChosen g o.p.id slot word }

theorem anchor_activation_needs_word (R : Rules) (anchor) (g : Game) (o : GO)
    (index slot word : Nat) (pos : TurnPos)
    (registered : anchor (l1 g o.p).name index = some (slot, word))
    (unselected : anchorChosen g o.p.id slot word = false) :
    (withAnchorActivations R anchor).actWhen o index pos g = false := by
  simp [withAnchorActivations, registered, unselected]

private def anchorEntryExample : Game :=
  let card : SB.Perm :=
    { id := 0, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 1, picks := fun _ => 1 }

theorem effect_entry_records_anchor :
    let after := (chooseAnchorEntry 0 3 0 77 99).run anchorEntryExample
    anchorChosen after 1 3 99 = true ∧ anchorChosen after 1 3 77 = false ∧
      anchorChosen after 0 3 99 = false := by
  decide

example :
    let blocked := { anchorEntryExample with ext := fun tag =>
      if tag = ReplGame.rTag then
        [[-1, 0, 6, 0, ReplGame.zc .hand, ReplGame.zc .battlefield, 11, 0, 0, -1, 0]]
      else [] }
    let after := (chooseAnchorEntry 0 3 0 77 99).run blocked
    anchorChosen after 1 3 99 = false ∧ (findBf after 1).isNone = true := by
  decide

private def exileEntrySelections (source : Nat) (simultaneous chosen : List Nat)
    (eligible : GO → Bool) : EffI :=
  (chosen.eraseDups.filter (fun id => id != source && !simultaneous.contains id)).foldr (fun id rest =>
    .seq (.look (fun g => if (objById g id).any (fun o => CardWords.isCard o && eligible o)
          then 1 else 0) fun selected =>
        if selected == 1 then ReplGame.replT (.move id .exile) else .prims source []) rest)
    (.prims source [])

private def entryExileReceipts (g : Game) (start count : Nat) (chosen : List Nat) : List Nat :=
  ((g.evs.drop start).take count).filterMap fun
    | .zone old fresh _ .exile => if chosen.contains old then some fresh else none
    | _ => none

private def entryMoveHappened (g : Game) (start source permanent : Nat) : Bool :=
  (g.evs.drop start).any fun
    | .zone old fresh _ .battlefield => old == source && fresh == permanent
    | _ => false

private def resolveEntryExiles (source slot : Nat) (simultaneous chosen : List Nat)
    (eligible : GO → Bool) (enter : EffI) : EffI :=
  .look (fun g => if (objById g source).any (fun o => o.zone != .stack && canMoveCardIn g .battlefield o)
      then 1 else 0) fun possible =>
    if possible = 0 then enter else
      .look (fun g => g.evs.length) fun start =>
      .seq (exileEntrySelections source simultaneous chosen eligible)
        (.look (fun g => g.evs.length - start) fun count =>
          .bind enter fun permanent =>
            ReplGame.lookL (fun g => if entryMoveHappened g (start + count) source permanent then
              entryExileReceipts g start count chosen else []) fun exiled =>
                exiled.foldr (fun id rest => .seq (record permanent (.printed slot) id) rest)
                  (.prims source []))

/-- 614.14: when an effect moves a configured card onto the battlefield,
its entry replacement may exile selected cards. The simultaneous list
contains other objects changing zones in the same event. The link uses
the new identities of the cards actually exiled by this replacement. -/
def moveWithLinkedEntryExiles (source slot : Nat) (simultaneous chosen : List Nat)
    (eligible : GO → Bool) : EffI :=
  let decode := ReplGame.dkG (fun id zone => .move id zone) (fun _ => .prims source [])
  ReplGame.evT (ReplGame.evMove source .battlefield)
    (fun result => match result with
      | .move id _ .battlefield _ =>
          resolveEntryExiles id slot simultaneous chosen eligible (decode result)
      | _ => decode result)
    (resolveEntryExiles source slot simultaneous chosen eligible (.move source .battlefield))

private def linkedEntryFixture : Game :=
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 2, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  { anchorEntryExample with
    objs := anchorEntryExample.objs ++ [{ zone := .graveyard, p := p }]
    fresh := 2 }

#guard
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 2, tough := 2, damage := 0,
      dt := false, legend := false, creatureOrBattle := true }
  let g := (record 1 (.printed 4) 5).run linkedEntryFixture
  let move := (ReplGame.replT (moveWithSourceLink 0 1 3)).run g
  let token := (ReplGame.replT (tokenWithSourceLinks 1 3 p)).run g
  let emblem := (ReplGame.replT (emblemWithSourceLink 1 3 0)).run g
  let denied := { g with ext := fun tag => if tag == ReplGame.rTag then
    [[-1, 0, 6, 0, ReplGame.zc .hand, ReplGame.zc .battlefield, 11, 0, 0, -1, 0]]
    else [] }
  let blocked := (ReplGame.replT (moveWithSourceLink 0 1 3)).run denied
  let use := useSourceChoice 2 3 (.printed 4) fun amount => .prims 1 [.life 0 (Int.ofNat amount)]
  refsG 2 (.printed 3) move == [1] && refsG 2 (.printed 3) token == [1] &&
    refsG 2 (.printed 3) emblem == [1] && (refsG 2 (.printed 3) blocked).isEmpty &&
    [(use.run move).pls[0]?.map (·.life), (use.run token).pls[0]?.map (·.life),
      (use.run emblem).pls[0]?.map (·.life)] == [some 25, some 25, some 25]

private def graveyardEntryCard (card : GO) : Bool := card.zone == .graveyard

theorem entry_replacement_exile_link :
    let after := (moveWithLinkedEntryExiles 0 3 [] [0, 1, 1] graveyardEntryCard).run linkedEntryFixture
    let entryId := ((EffI.move 1 .exile).run linkedEntryFixture).fresh
    refsG entryId (.printed 3) after = [2] ∧
      (exileEntrySelections 0 [1] [1] graveyardEntryCard).run linkedEntryFixture = linkedEntryFixture := by
  refine ⟨?_, rfl⟩
  have unchanged (simultaneous chosen : List Nat) :
      (moveWithLinkedEntryExiles 0 3 simultaneous chosen graveyardEntryCard).run linkedEntryFixture =
        (resolveEntryExiles 0 3 simultaneous chosen graveyardEntryCard (.move 0 .battlefield)).run
          linkedEntryFixture := by
    let move := ReplGame.evMove 0 .battlefield
    let event := ReplOne.REv.move 0 .hand .battlefield {}
    have proposed : move linkedEntryFixture = some event := rfl
    have result : ReplGame.replG linkedEntryFixture event = some event := rfl
    have written : ReplGame.wbF (ReplGame.evMove 0 .battlefield) linkedEntryFixture = linkedEntryFixture := rfl
    unfold moveWithLinkedEntryExiles
    rw [ReplGame.evT_run]
    rw [show ReplGame.evMove 0 .battlefield linkedEntryFixture = some event from proposed]
    dsimp only
    rw [result]
    simp only [ite_true, written]
  have enterable :
      (objById linkedEntryFixture 0).any (fun o => o.zone != .stack && canMoveCardIn linkedEntryFixture .battlefield o) =
        true := rfl
  have exiled :
      (exileEntrySelections 0 [] [0, 1, 1] graveyardEntryCard).run linkedEntryFixture =
        (EffI.move 1 .exile).run linkedEntryFixture := by
    rfl
  simp only [unchanged, resolveEntryExiles, EffI.run, enterable, ite_true, if_neg (by decide : (1 : Nat) ≠ 0),
    ReplGame.lookL_run, exiled]
  let exileGame := (EffI.move 1 .exile).run linkedEntryFixture
  let entered := (EffI.move 0 .battlefield).run exileGame
  have eventLog : entered.evs = exileGame.evs ++ [.zone 0 exileGame.fresh .hand .battlefield] := by
    simp [entered, exileGame, EffI.run, StickerClock.renewMoved, entZ, entFixGame, moveFirst,
      firstTo, finishFirstMove, StickerClock.renew, canMoveCardIn, canMoveCard, nbf, nbfx, fixd,
      linkedEntryFixture, anchorEntryExample, SB.Perm.nonperm]
  have pregameLog : linkedEntryFixture.evs = [] := rfl
  have present : entryMoveHappened entered
      (linkedEntryFixture.evs.length + (exileGame.evs.length - linkedEntryFixture.evs.length))
      0 exileGame.fresh = true := by
    simp [entryMoveHappened, eventLog, pregameLog]
  have receipts : entryExileReceipts entered linkedEntryFixture.evs.length
      (exileGame.evs.length - linkedEntryFixture.evs.length) [0, 1, 1] = [2] := by
    have exileLog : exileGame.evs = [.zone 1 2 .graveyard .exile] := by
      simp [exileGame, EffI.run, StickerClock.renewMoved, entZ, moveFirst, firstTo, finishFirstMove,
        canMoveCardIn, canMoveCard, nbf, nbfx, fixd, linkedEntryFixture, anchorEntryExample]
    simp [entryExileReceipts, eventLog, pregameLog, exileLog]
  have keepsLinks (source : Nat) (zone : Zone) (g : Game) :
      ((EffI.move source zone).run g).links = g.links := by
    simp only [EffI.run]
    split
    · rfl
    · change (entZ _ _ (moveFirst _ _ g)).links = g.links
      unfold entZ
      split <;> change (moveFirst _ _ g).links = g.links <;> unfold moveFirst <;> split <;> rfl
  have linksEmpty : entered.links = [] := by
    exact (keepsLinks 0 .battlefield exileGame).trans (keepsLinks 1 .exile linkedEntryFixture)
  change refsG exileGame.fresh (.printed 3)
    ((List.foldr (fun id rest => EffI.seq (record exileGame.fresh (.printed 3) id) rest) (EffI.prims 0 [])
      (if entryMoveHappened entered
        (linkedEntryFixture.evs.length + (exileGame.evs.length - linkedEntryFixture.evs.length))
        0 exileGame.fresh then
        entryExileReceipts entered linkedEntryFixture.evs.length
          (exileGame.evs.length - linkedEntryFixture.evs.length) [0, 1, 1]
       else [])).run entered) = [2]
  rw [present, if_pos rfl, receipts]
  simp [refsG, record, EffI.run, runPrims, linksEmpty, Linked.refs, Linked.record]

/-- 607.5: the two abilities installed by one effect share a captured
grant identity. Different grant effects reserve different identities. -/
def withNewLinkedPair (slot : Nat) (install : Linked.Pair → EffI) : EffI :=
  .look Game.fresh fun grant =>
    .seq (.book (fun g => { g with fresh := g.fresh + 1 })
      (fun _ => ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩)) (install (.granted grant slot))

theorem withNewLinkedPair_run (slot : Nat) (install : Linked.Pair → EffI) (g : Game) :
    (withNewLinkedPair slot install).run g =
      (install (.granted g.fresh slot)).run { g with fresh := g.fresh + 1 } := rfl

/-- Consecutive grants of the same slot keep both records on the same
object without letting either grant consume the other's value. -/
theorem successiveGrants_apart (g : Game) (object slot first second : Nat) :
    let linked := (withNewLinkedPair slot (fun p => record object p first)).run g
    let result := (withNewLinkedPair slot (fun p => record object p second)).run linked
    refsG object (.granted g.fresh slot) result = refsG object (.granted g.fresh slot) g ++ [first] ∧
      refsG object (.granted (g.fresh + 1) slot) result =
        refsG object (.granted (g.fresh + 1) slot) g ++ [second] ∧
      refsG object (.printed slot) result = refsG object (.printed slot) g := by
  simp [withNewLinkedPair_run, refsG, record, EffI.run, Linked.refs, Linked.record, List.filter_append]

/-! ## Theorems -/

theorem record_run (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) :
    ((record o p v).run g).links = Linked.record g.links o p v ∧ ((record o p v).run g).objs = g.objs := ⟨rfl, rfl⟩

/-- 607.1: after the first ability records v, the second refers to v (after the earlier records) -/
theorem refers_after_record (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) :
    refsG o p ((record o p v).run g) = refsG o p g ++ [v] := Linked.refs_record _ _ _ _

/-- 607.1/607.4: a record of another pair of the same object is not seen -/
private theorem recordSourceLinks_refs (source slot recipient : Nat) (ids : List Nat) (g : Game) :
    refsG recipient (.printed slot) (recordSourceLinks source slot ids g) =
      refsG recipient (.printed slot) g ++ ((ids.filter (· == recipient)).map fun _ => source) := by
  induction ids generalizing g with
  | nil => simp [recordSourceLinks]
  | cons id rest ih =>
    change refsG recipient (.printed slot)
      (recordSourceLinks source slot rest ((record id (.printed slot) source).run g)) = _
    rw [ih]
    by_cases same : id = recipient
    · subst id
      simp [refers_after_record, List.append_assoc]
    · have other : refsG recipient (.printed slot) ((record id (.printed slot) source).run g) =
          refsG recipient (.printed slot) g := Linked.other_object g.links recipient id _ _ _ same
      simp [same, other]

theorem tokenWithSourceLinks_refs (source slot recipient : Nat) (profile : SB.Perm) (g : Game) :
    let after := (ReplGame.replT (.token profile)).run g
    refsG recipient (.printed slot) ((ReplGame.replT (tokenWithSourceLinks source slot profile)).run g) =
      refsG recipient (.printed slot) after ++
        (((linkedTokenArrivals g.evs.length after).filter (· == recipient)).map fun _ => source) :=
  recordSourceLinks_refs source slot recipient _ _

theorem emblemWithSourceLink_refs (source slot player : Nat) (g : Game)
    (unused : objById g g.fresh = none) :
    refsG g.fresh (.printed slot) ((ReplGame.replT (emblemWithSourceLink source slot player)).run g) =
      refsG g.fresh (.printed slot) g ++ [source] := by
  have found : objById (emblemG g player) g.fresh = some (emblemNew player g.fresh) := by
    simp [objById, emblemG, emblemNew, List.find?_append, show
      (g.objs.find? fun o => o.p.id == g.fresh) = none from unused]
  change refsG g.fresh (.printed slot)
    (recordSourceLinks source slot (linkedEmblemArrival player g.fresh (emblemG g player))
      (emblemG g player)) = _
  have fresh : g.fresh < (emblemG g player).fresh := Nat.lt_succ_self _
  have arrived : linkedEmblemArrival player g.fresh (emblemG g player) = [g.fresh] := by
    simp [linkedEmblemArrival, fresh, found, emblemNew]
  rw [recordSourceLinks_refs, arrived]
  simp [emblemG, refsG]

theorem other_pair_unseen (o : Nat) (p q : Linked.Pair) (v : Nat) (h : q ≠ p) (g : Game) :
    refsG o q ((record o p v).run g) = refsG o q g := Linked.other_ability g.links o q p v (Ne.symm h)

/-- 607.1: a record of another object is not seen -/
theorem other_object_unseen (o o' : Nat) (p q : Linked.Pair) (v : Nat) (h : o' ≠ o) (g : Game) :
    refsG o' q ((record o p v).run g) = refsG o' q g := Linked.other_object g.links o' o q p v (Ne.symm h)

/-- 607.5a: a chosen value that was never recorded: the second ability does nothing -/
theorem undefined_nothing (o : Nat) (p : Linked.Pair) (k : Nat → EffI) (g : Game) (h : refsG o p g = []) :
    (useChosen o p k).run g = g := by
  simp [useChosen, EffI.run, h, runPrims]

/-- 607.2d: a recorded choice: the second ability runs with the latest value -/
theorem uses_latest (o : Nat) (p : Linked.Pair) (v : Nat) (k : Nat → EffI) (g : Game) :
    (useChosen o p k).run ((record o p v).run g) = (k v).run ((record o p v).run g) := by
  simp [useChosen, EffI.run, refers_after_record]

theorem useSourceChoice_after_record (entrant source linkSlot : Nat)
    (sourcePair : Linked.Pair) (use : Nat → EffI) (g : Game) :
    let linked := (record entrant (.printed linkSlot) source).run g
    (useSourceChoice entrant linkSlot sourcePair use).run linked =
      (useChosen source sourcePair use).run linked :=
  uses_latest entrant (.printed linkSlot) source (fun origin => useChosen origin sourcePair use) g

theorem uses_note (o : Nat) (p : Linked.Pair) (read : Game → Nat) (use : Nat → EffI) (g : Game) :
    (useChosen o p use).run ((note o p read).run g) =
      (use (read g)).run ((note o p read).run g) :=
  uses_latest o p (read g) use g

theorem uses_word (o slot player key first second : Nat) (rest : List Nat) (use : Nat → EffI)
    (g : Game) (chosen : g.picks (player, key) < (first :: second :: rest).length) :
    let after := (chooseWord o slot player key first second rest).run g
    (useChosen o (.printed slot) use).run after =
      (use ((first :: second :: rest).getD (g.picks (player, key)) first)).run after := by
  simpa only [chooseWord, EffI.run, pickC, chosen, decide_true, Bool.true_and,
    Bool.false_or, ite_true] using
    uses_latest o (.printed slot) ((first :: second :: rest).getD (g.picks (player, key)) first) use g

/-- 607.3 with nothing recorded: "each exiled card" is no card: nothing happens -/
theorem each_none (o : Nat) (p : Linked.Pair) (k : Nat → EffI) (g : Game) (h : refsG o p g = []) :
    (eachRef o p k).run g = g := by
  simp [eachRef, EffI.run, h, runPrims]

/-- the ledger is bookkeeping: recording keeps every game valid (it is an effect of the language) -/
theorem record_valid (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) (h : Valid12 g) :
    Valid12 ((record o p v).run g) := EffI.valid _ g h

/-- 400.7: an object id never issued has no records, so the new object a zone change creates
(id = fresh) starts with every pair empty -/
theorem fresh_no_links (g : Game) (hl : ∀ r ∈ g.links, r.obj < g.fresh) (p : Linked.Pair) :
    refsG g.fresh p g = [] := by
  unfold refsG Linked.refs; simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro r hr; have := hl r hr; simp; omega

end CR.LinkedLoop
