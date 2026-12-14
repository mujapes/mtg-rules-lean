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

/-- Read only a card that actually arrived by this draw, after the
recorded start of the instruction. -/
def drawnHandCard (g : Game) (player firstEvent id : Nat) : Option GO :=
  let events := g.evs.drop firstEvent
  let moved := events.any fun
    | .zone _ new .library .hand => new == id
    | _ => false
  if events.contains (drawEv player) && moved then findHand g player id else none

/-- The available information at the reveal decision is the drawing
player's own observation of the new card. -/
def mayRevealDraw (g : Game) (player firstEvent id : Nat) (allowed : Game → GO → Bool) : Bool :=
  (drawnHandCard g player firstEvent id).any fun card =>
    (Visibility.faceName g player card).isSome && allowed g card

/-- 121.9: the card is visible to the drawing player before they decide.
A prevented draw offers no reveal. If chosen, the public reveal lasts
through the part of the instruction that uses the revealed card. -/
def drawMayReveal (player key : Nat) (allowed : Game → GO → Bool) (use : Nat → EffI) : EffI :=
  .look (·.evs.length) fun firstEvent =>
    .bind (.draw player) fun id =>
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
  let after := (EffI.draw player).run g
  let eligible := fun board branch => branch == 0 || mayRevealDraw board player g.evs.length g.fresh allowed
  have closed : mayRevealDraw after player g.evs.length g.fresh allowed = false := by
    simp [after, mayRevealDraw, absent]
  change (if pickC after player key false 0 2 eligible == 1 then
    CovR93.revealWhile [g.fresh] (use g.fresh) else .prims 0 []).run after = after
  have decline : pickC after player key false 0 2 eligible = 0 := by
    unfold pickC
    simp only [eligible, closed, Bool.false_or, Bool.or_false]
    split
    · rename_i selected
      simp only [Bool.and_eq_true, beq_iff_eq] at selected
      exact selected.2
    · rfl
  simp [decline, EffI.run, runPrims]

end CR.DrawEvent
