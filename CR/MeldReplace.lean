/-!
# GAP 236 (713.8d): replacements on a melded permanent leaving — literal reading
A replacement that matches EITHER card, once applied, applies to both (713.8d), so the two cards
always arrive in the same zone. Commander exemption (903.9b-c): a commander card may go to the
command zone alone. Flagged in HOLES-FILLED: matching only one card still moves both.
-/
namespace CR.MeldRep

structure Rep (Z C : Type) where
  matches_ : C → Bool
  dest : Z

/-- the chosen replacement (if it matches at least one of the two cards) redirects BOTH -/
def destOf {Z C} (base : Z) (a b : C) (r : Option (Rep Z C)) : Z × Z :=
  match r with
  | some r => if r.matches_ a || r.matches_ b then (r.dest, r.dest) else (base, base)
  | none => (base, base)

theorem same_zone {Z C} (base : Z) (a b : C) (r : Option (Rep Z C)) : (destOf base a b r).1 = (destOf base a b r).2 := by
  unfold destOf; split
  · split <;> rfl
  · rfl

/-- the land half of a meld is exiled by "creature card -> exile" because the creature half matched -/
theorem one_match_moves_both {Z C} (base : Z) (a b : C) (r : Rep Z C) (ha : r.matches_ a = true) :
    destOf base a b (some r) = (r.dest, r.dest) := by simp [destOf, ha]

/-- 903.9b-c: commander card may go to the command zone; the other card keeps the pair's destination -/
def withCommander {Z} (pair : Z × Z) (cmdA : Bool) (cz : Z) : Z × Z := if cmdA then (cz, pair.2) else pair
end CR.MeldRep
