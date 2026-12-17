import CR.EffDraw
import CR.GameTurnLoop
import CR.CovR93
/-!
# 121.1, 121.4, 121.5: a draw is an event of its own (R36, GAPS 345)

* 121.1 "A player draws a card by putting the top card of their library into their hand."
* 121.5 "If an effect moves cards from a player's library to that player's hand without using the word
  'draw,' the player has not drawn those cards. This makes a difference for abilities that trigger on
  drawing cards ..."
Since R36 every draw of the loop (turn draw `drawG`, effect draw `EffI.draw`) emits `Gm.drawEv pl`
(Event.ext 13 [pl]) after its library-to-hand zone event; the generic move `moveFirst` (any "put into
hand" that is not a draw, `EffI.first`) emits only the zone event, so a "whenever a player draws" trigger
matching `drawEv` is told apart from such a move.
-/
namespace CR.DrawEvent
open CR CR.Gm CR.GameValid

/-- the generic first-object move emits at most one event, and that event is a zone change -/
theorem firstTo_zone (q : GO → Bool) (z : Zone) (f : Nat) :
    ∀ (l : List GO) r, firstTo q z f l = some r → ∃ a b c d, r.2 = .zone a b c d
  | [], _, h => by simp [firstTo] at h
  | o :: os, r, h => by
    unfold firstTo at h
    split at h
    · cases h; exact ⟨_, _, _, _, rfl⟩
    · cases hd : firstTo q z f os with
      | none => simp [hd] at h
      | some r' =>
        simp [hd] at h; subst h
        exact firstTo_zone q z f os r' hd

/-- THEOREM (121.5): a library-to-hand move that is not a draw (any `moveFirst`) adds no draw event:
the list of draw events is unchanged -/
theorem move_no_draw (q : GO → Bool) (z : Zone) (g : Game) (pl : Nat) :
    (moveFirst q z g).evs.filter (· == drawEv pl) = g.evs.filter (· == drawEv pl) := by
  unfold moveFirst
  split
  · rfl
  · rename_i r h
    obtain ⟨a, b, c, d, he⟩ := firstTo_zone q z g.fresh g.objs r h
    simp [he, drawEv]

/-- THEOREM (121.1, effect draw): with a card in the library, the effect draw ends with pl's draw event -/
theorem eff_draw_event (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = true) (hl : liveP g pl = true) :
    ∃ l, ((EffI.draw pl).run g).evs = l ++ [drawEv pl] := by
  simp only [EffI.run, hl, Bool.not_true, Bool.false_eq_true, if_false, h, if_true, drawEvG]; exact ⟨_, rfl⟩

/-- THEOREM (121.4): an attempted draw from an empty library emits no event at all (no card is drawn) -/
theorem eff_draw_empty (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false) :
    ((EffI.draw pl).run g).evs = g.evs := by
  by_cases hl : liveP g pl
  · exact (EffDraw.draw_none_objs pl g h hl).2.1
  · simp [EffI.run, hl]

/-- THEOREM (121.1, turn draw 504.1): a successful turn draw emits the zone event then the draw event -/
theorem turn_draw_event (ap : Nat) (g : Game) (r) (h : drawL ap g.fresh g.objs = some r) :
    ∃ old, (drawG ap g).evs = g.evs ++ [.zone old g.fresh .library .hand, drawEv ap] :=
  draw_one_event ap g r h

/-- THEOREM (121.4): a turn draw from an empty library emits no event -/
theorem turn_draw_empty (ap : Nat) (g : Game) (h : drawL ap g.fresh g.objs = none) :
    (drawG ap g).evs = g.evs := by
  simp [drawG, h]

/-- 121.6b: after the batch-size replacement is committed, the first
individual draw and everything replacing it finish before the remaining
draws read the game. The next draw therefore sees the replacement's
zone changes and write-back. -/
theorem replaced_batch_draw_resumes (g : Game) (player requested remaining : Nat)
    (multiple : 2 ≤ requested)
    (count : ReplGame.drawBatchCount player requested g = remaining + 1) :
    let marked := ReplGame.wbG (ReplGame.traceG g (.drawBatch player requested)) g
    let first := (ReplGame.replT (.draw player)).run marked
    (ReplGame.replT (ReplGame.drawBatchE player requested)).run g =
      (ReplGame.replT (ReplGame.rep (.draw player) remaining)).run first := by
  simp [ReplGame.drawBatchE, Nat.not_lt.mpr multiple, ReplGame.replT,
    EffI.run, count, ReplGame.rep]

/-- Read only a card that actually arrived by this draw, after the
recorded start of the instruction. -/
def drawnHandCard (g : Game) (player firstEvent id : Nat) : Option GO :=
  let events := g.evs.drop firstEvent
  let moved := events.any fun
    | .zone _ new .library .hand => new == id
    | _ => false
  if events.contains (drawEv player) && moved then findHand g player id else none

/-- 702.94a: use the individual draw's event boundary to distinguish
the first draw of this turn from another draw or a move into hand. -/
def firstTurnDrawCard (g : Game) (player start id : Nat) : Option GO :=
  let first := GameValidAll.turnEventStart g
  if start < first || (((g.evs.take start).drop first).contains (drawEv player)) then none
  else match g.evs.drop start with
    | .zone _ arrived .library .hand :: drawn :: _ =>
      if arrived == id && drawn == drawEv player then findHand g player id else none
    | _ => none

theorem firstTurnDrawCard_prior (g : Game) (player start id : Nat)
    (prior : drawEv player ∈ (g.evs.take start).drop (GameValidAll.turnEventStart g)) :
    firstTurnDrawCard g player start id = none := by
  have drawn := List.contains_iff_mem.mpr prior
  simp only [firstTurnDrawCard, drawn, Bool.or_true, ite_true]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card (id : Nat) : GO :=
    { zone := .library, owner := 0, p :=
      { id, ctrl := 0, name := id, tough := 2, damage := 0, dt := false,
        legend := false, creatureOrBattle := true } }
  let initial : Game := { objs := [card 1, card 2], pls := [player], fresh := 3 }
  let once := (EffI.draw 0).run initial
  let twice := (EffI.draw 0).run once
  (firstTurnDrawCard once 0 0 3).isSome && (firstTurnDrawCard twice 0 0 4).isNone &&
    (firstTurnDrawCard twice 0 once.evs.length 4).isNone &&
    (firstTurnDrawCard ((EffI.move 1 .hand).run initial) 0 0 3).isNone

/-- 121.6c: the follow-up applies only to the card drawn by the original
instruction. If a replacement applies, perform the draw instruction
through the normal replacement step without the follow-up. -/
def withOriginalDraw (player : Nat) (use : Nat → Nat → EffI) : EffI :=
  .look (fun g => (ReplGame.traceG g (.draw player)).length) fun replacements =>
    if replacements != 0 then .draw player else
      .look (·.evs.length) fun firstEvent =>
        .bind (.draw player) fun id =>
          .look (fun g => (drawnHandCard g player firstEvent id).isSome.toNat) fun arrived =>
            if arrived == 1 then use firstEvent id else .prims 0 []

theorem replaced_draw_skips_followup (g : Game) (player : Nat) (use : Nat → Nat → EffI)
    (replaced : (ReplGame.traceG g (.draw player)).length ≠ 0) :
    (ReplGame.replT (withOriginalDraw player use)).run g =
      (ReplGame.replT (.draw player)).run g := by
  unfold withOriginalDraw
  change (ReplGame.replT (if (ReplGame.traceG g (.draw player)).length != 0 then .draw player else _)).run g = _
  rw [if_pos (by simp [replaced])]

/-- The available information at the reveal decision is the drawing
player's own observation of the new card. -/
def mayRevealDraw (g : Game) (player firstEvent id : Nat) (allowed : Game → GO → Bool) : Bool :=
  (drawnHandCard g player firstEvent id).any fun card =>
    (Visibility.faceName g player card).isSome && allowed g card

/-- 121.9: the card is visible to the drawing player before they decide.
A prevented draw offers no reveal. If chosen, the public reveal lasts
through the part of the instruction that uses the revealed card. -/
def drawMayReveal (player key : Nat) (allowed : Game → GO → Bool) (use : Nat → EffI) : EffI :=
  withOriginalDraw player fun firstEvent id =>
    .choose player key false 0 2 (fun g branch => branch == 0 || mayRevealDraw g player firstEvent id allowed)
      (fun branch => if branch == 1 then CovR93.revealWhile [id] (use id) else .prims 0 [])

theorem reveal_offer_visible (g : Game) (player firstEvent id : Nat) (allowed : Game → GO → Bool)
    (offered : mayRevealDraw g player firstEvent id allowed = true) :
    ∃ card name, drawnHandCard g player firstEvent id = some card ∧
      Visibility.faceName g player card = some name := by
  unfold mayRevealDraw at offered
  cases arrived : drawnHandCard g player firstEvent id with
  | none => simp [arrived] at offered
  | some card =>
    simp only [arrived, Option.any_some, Bool.and_eq_true] at offered
    obtain ⟨name, shown⟩ := Option.isSome_iff_exists.mp offered.1
    exact ⟨card, name, rfl, shown⟩

/-- If the card was not drawn, even a submitted reveal choice leaves
the resulting draw state alone. -/
theorem draw_no_reveal (g : Game) (player key : Nat) (allowed : Game → GO → Bool) (use : Nat → EffI)
    (absent : drawnHandCard ((EffI.draw player).run g) player g.evs.length g.fresh = none) :
    (drawMayReveal player key allowed use).run g = (EffI.draw player).run g := by
  unfold drawMayReveal withOriginalDraw
  change (if (ReplGame.traceG g (.draw player)).length != 0 then EffI.draw player else _).run g = _
  split
  · rfl
  · change (if (drawnHandCard ((EffI.draw player).run g) player g.evs.length g.fresh).isSome.toNat == 1
        then _ else EffI.prims 0 []).run ((EffI.draw player).run g) = _
    rw [absent]
    rfl

/-- 121.3 and 121.3a: a choice to draw checks the recipient, even
when another player decides. An empty library is still a valid choice. -/
def drawChoiceOK (g : Game) (recipient : Nat) : Bool :=
  liveP g recipient && !ReplGame.costProhibited g (.draw recipient)

def offerDraw (chooser recipient key : Nat) (accept decline : EffI) : EffI :=
  .choose chooser key false 0 2 (fun g option => option == 0 || drawChoiceOK g recipient)
    (fun option => if option == 1 then .seq (.draw recipient) accept else decline)

theorem offer_draw_accepted (g : Game) (chooser recipient key : Nat) (accept decline : EffI)
    (chosen : g.picks (chooser, key) = 1) (eligible : drawChoiceOK g recipient = true) :
    (offerDraw chooser recipient key accept decline).run g = accept.run ((EffI.draw recipient).run g) := by
  simp [offerDraw, EffI.run, pickC, chosen, eligible]

theorem offer_draw_refused (g : Game) (chooser recipient key : Nat) (accept decline : EffI)
    (prohibited : ReplGame.costProhibited g (.draw recipient) = true) :
    (offerDraw chooser recipient key accept decline).run g = decline.run g := by
  have closed : drawChoiceOK g recipient = false := by simp [drawChoiceOK, prohibited]
  change (if pickC g chooser key false 0 2 (fun board option => option == 0 || drawChoiceOK board recipient) == 1
    then EffI.seq (.draw recipient) accept else decline).run g = _
  have pick : pickC g chooser key false 0 2 (fun board option => option == 0 || drawChoiceOK board recipient) = 0 := by
    unfold pickC
    simp only [closed, Bool.false_or, Bool.or_false]
    split
    · rename_i chosen
      simp only [Bool.and_eq_true, beq_iff_eq] at chosen
      exact chosen.2
    · rfl
  simp [pick]

end CR.DrawEvent
