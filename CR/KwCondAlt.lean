import CR.KwAltLoop
/-!
# Conditions of conditional alternative costs on the loop's event log: 702.173 freerunning,
# 702.187 mayhem; 702.191 increment's trigger condition (R29)

The loop's game keeps every event in `Game.evs`; "this turn" is the part of the log after the turn's
start index `st` (as KwAltLoop.lostLifeThisTurn for 702.137a spectacle). The cost parts are
alternative costs (KwAltLoop.altR); that `Rules.alts` does not yet read the game, so these
conditions can't gate the offer in castC, is GAPS 336 (2).
* 702.173a freerunning: "a player was dealt combat damage this turn by a creature that, at the time it
  dealt that damage, was an Assassin creature or a commander under your control": `freerunOK` reads
  the combat-damage events (Event.dmgPl _ _ _ true, 510.2) and asks the quality of the source AS IT
  WAS (a predicate on the source id given by last-known information, 608.2h: `was`): free_iff,
  free_noncombat (noncombat damage never counts).
* 702.187a/b mayhem: "as long as you discarded this card this turn": `discardedThisTurn` = a zone
  event hand -> graveyard naming the card in this turn's log (701.9a discard moves a card from hand to
  graveyard): mayhem_iff. 702.187c (play, no cost): same condition, no separate statement.
* 702.191a increment: the trigger condition "the amount of mana spent is greater than this
  creature's power or toughness": `incrOK`, incr_iff; 702.191b each instance triggers separately
  (one trigger per instance in Rules.abil): no separate statement. The amount spent per cast is not
  recorded by castC: GAPS 340.
-/
namespace CR.KwCondAlt
open CR CR.Gm CR.GameValid

/-- 702.173a: some combat damage to a player this turn from a source that was a qualifying creature -/
def freerunOK (evs : List Event) (st : Nat) (was : Nat → Bool) : Bool :=
  (evs.drop st).any fun e => match e with
    | .dmgPl src _ n true => was src && decide (0 < n)
    | _ => false

theorem free_iff (evs : List Event) (st : Nat) (was : Nat → Bool) :
    freerunOK evs st was = true ↔ ∃ src pl n, Event.dmgPl src pl n true ∈ evs.drop st ∧ was src = true ∧ 0 < n := by
  unfold freerunOK; rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    match e, h with
    | .dmgPl src pl n true, h => simp at h; exact ⟨src, pl, n, he, h.1, h.2⟩
  · rintro ⟨src, pl, n, he, hw, hn⟩
    exact ⟨_, he, by simp [hw, hn]⟩

/-- noncombat damage never satisfies freerunning -/
theorem free_noncombat (src pl n : Nat) (was : Nat → Bool) :
    freerunOK [Event.dmgPl src pl n false] 0 was = false := by simp [freerunOK]

/-- 702.187a/b: card c (old id) was discarded this turn: hand -> graveyard zone event -/
def discardedThisTurn (evs : List Event) (st c : Nat) : Bool :=
  (evs.drop st).any fun e => match e with
    | .zone old _ .hand .graveyard => old == c
    | _ => false

theorem mayhem_iff (evs : List Event) (st c : Nat) :
    discardedThisTurn evs st c = true ↔ ∃ n, Event.zone c n .hand .graveyard ∈ evs.drop st := by
  unfold discardedThisTurn; rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    match e, h with
    | .zone old n .hand .graveyard, h => simp at h; subst h; exact ⟨n, he⟩
  · rintro ⟨n, he⟩
    exact ⟨_, he, by simp⟩

/-- 702.191a: increment's condition (spent = mana spent on the spell) -/
def incrOK (isCre : Bool) (spent pow tough : Nat) : Bool := isCre && (decide (pow < spent) || decide (tough < spent))

theorem incr_iff (isCre : Bool) (spent pow tough : Nat) :
    incrOK isCre spent pow tough = true ↔ isCre = true ∧ (pow < spent ∨ tough < spent) := by
  simp [incrOK]

end CR.KwCondAlt
