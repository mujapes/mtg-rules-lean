/-!
# 702.52 dredge: a draw replacement gated by library size

702.52a: functions only while the card is in its owner's graveyard. "Dredge N" = as long as you
have at least N cards in your library, if you would draw a card, you may instead mill N cards
(701.17: top N library cards to the graveyard) and return this card from the graveyard to hand.
702.52b: with fewer than N cards in library you can't dredge at all (no partial mill).
Zones are lists of card ids, library top first.
-/
namespace CR.Dredge

structure Z where
  lib  : List Nat
  hand : List Nat
  gy   : List Nat

/-- 121.1: a plain draw (empty library: nothing; 704.5b handles the loss) -/
def draw (z : Z) : Z :=
  match z.lib with
  | [] => z
  | c :: l => { z with lib := l, hand := c :: z.hand }

/-- 702.52a/b: may this card's dredge N replace this draw? -/
def can (z : Z) (card n : Nat) : Bool := card ∈ z.gy && n ≤ z.lib.length

/-- the replaced event: mill N, card from graveyard to hand -/
def dredge (z : Z) (card n : Nat) : Z :=
  { lib := z.lib.drop n, hand := card :: z.hand, gy := z.lib.take n ++ z.gy.erase card }

/-- one draw with the player's choice: `some (card, n)` = dredge with that card (if legal) -/
def drawOr (z : Z) : Option (Nat × Nat) → Z
  | some (c, n) => if can z c n then dredge z c n else draw z
  | none => draw z

/-- 702.52b: dredging never happens short of N library cards — the draw is not replaced -/
theorem short_no_dredge (z : Z) (c n : Nat) (h : z.lib.length < n) : drawOr z (some (c, n)) = draw z := by
  simp [drawOr, can]; intro _; omega

/-- 702.52a: dredge mills exactly N -/
theorem mills_n (z : Z) (c n : Nat) (h : can z c n = true) :
    (drawOr z (some (c, n))).lib.length + n = z.lib.length := by
  simp only [can, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [drawOr, can, h, dredge]

/-- 702.52a: only a card in the graveyard dredges; it ends in hand, out of the graveyard copy it had -/
theorem returns_card (z : Z) (c n : Nat) (h : can z c n = true) : (drawOr z (some (c, n))).hand = c :: z.hand := by
  simp [drawOr, h, dredge]

theorem needs_gy (z : Z) (c n : Nat) (h : c ∉ z.gy) : drawOr z (some (c, n)) = draw z := by
  simp [drawOr, can, h]

/-- no card is created or lost: dredge and draw both permute the three zones' contents (counted) -/
theorem total_draw (z : Z) : (draw z).lib.length + (draw z).hand.length + (draw z).gy.length =
    z.lib.length + z.hand.length + z.gy.length := by
  unfold draw; split <;> simp_all <;> omega

theorem total_dredge (z : Z) (c n : Nat) (h : can z c n = true) :
    (dredge z c n).lib.length + (dredge z c n).hand.length + (dredge z c n).gy.length =
    z.lib.length + z.hand.length + z.gy.length := by
  simp only [can, Bool.and_eq_true, decide_eq_true_eq] at h
  have := List.length_erase_of_mem h.1
  simp [dredge, List.length_take, this]
  have : 0 < z.gy.length := List.length_pos_of_mem h.1
  omega

/-- 121.6 + 614: a replaced draw is no draw: dredging never takes the library's top card to hand -/
theorem dredge_not_draw (z : Z) (c n : Nat) (h : can z c n = true) :
    (drawOr z (some (c, n))).hand.length = z.hand.length + 1 ∧ (drawOr z (some (c, n))).hand.head? = some c := by
  simp [drawOr, h, dredge]

end CR.Dredge
