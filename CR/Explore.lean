/-!
# 701.44 explore / 701.50 connive (draw-and-counter family)
* explore: reveal top card; land => to hand; else +1/+1 counter, card stays on top or goes to
  graveyard (choice). Empty library: no card revealed => counter (701.44a "if no land revealed").
* connive N: draw N, discard N, +1/+1 counter per NONLAND card discarded (701.50a).
-/
namespace CR.Expl

structure S where
  lib : List Nat
  hand : List Nat
  gy : List Nat
  plus : Nat

def explore (isLand : Nat → Bool) (toGy : Bool) (s : S) : S :=
  match s.lib with
  | c :: r => if isLand c then { s with lib := r, hand := c :: s.hand }
              else if toGy then { s with lib := r, gy := c :: s.gy, plus := s.plus + 1 }
              else { s with plus := s.plus + 1 }
  | [] => { s with plus := s.plus + 1 }

theorem explore_land (isLand : Nat → Bool) (b : Bool) (s : S) (c : Nat) (r : List Nat) (h : s.lib = c :: r)
    (hl : isLand c = true) : (explore isLand b s).hand = c :: s.hand ∧ (explore isLand b s).plus = s.plus := by
  simp [explore, h, hl]

theorem explore_nonland_counter (isLand : Nat → Bool) (b : Bool) (s : S) (c : Nat) (r : List Nat) (h : s.lib = c :: r)
    (hl : isLand c = false) : (explore isLand b s).plus = s.plus + 1 := by
  cases b <;> simp [explore, h, hl]

/-- cards are only moved, never created or lost -/
theorem explore_cards (isLand : Nat → Bool) (b : Bool) (s : S) :
    let t := explore isLand b s; t.lib.length + t.hand.length + t.gy.length = s.lib.length + s.hand.length + s.gy.length := by
  simp only [explore]; split <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- connive counters = nonland discards -/
def connive (isLand : Nat → Bool) (discarded : List Nat) : Nat := (discarded.filter (!isLand ·)).length

theorem connive_le (isLand : Nat → Bool) (d : List Nat) : connive isLand d ≤ d.length := List.length_filter_le _ _
theorem connive_lands (isLand : Nat → Bool) (d : List Nat) (h : ∀ c ∈ d, isLand c = true) : connive isLand d = 0 := by
  simp [connive, List.filter_eq_nil_iff]; intro c hc; exact h c hc
end CR.Expl
