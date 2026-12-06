/-!
# GAP 97 (701.12a): exchange is all-or-nothing -> two phases: feasibility check, then apply.
# GAP 98 (701.12c/g): life exchange = gain/loss events. Rulings: if a player can't gain (lose)
life, the exchange with a higher (lower) total WON'T HAPPEN — neither life total changes.
So the can't-gain/lose check is part of phase 1 feasibility; no partial results from that.
(Replacement effects on the resulting gain/loss may still change amounts — 701.12c says so.)
# GAP 99 (701.14b): fight needs both creatures still legal; else nothing happens.
-/
namespace CR.ExchangeFight

structure P where
  life : Int
  cantGain : Bool
  cantLose : Bool

def feasible (a b : P) : Bool :=
  !(a.cantGain && b.life > a.life) && !(a.cantLose && b.life < a.life) &&
  !(b.cantGain && a.life > b.life) && !(b.cantLose && a.life < b.life)

def exchange (a b : P) : P × P :=
  if feasible a b then ({ a with life := b.life }, { b with life := a.life }) else (a, b)

theorem blocked_no_change : exchange ⟨5, true, false⟩ ⟨10, false, false⟩
    = (⟨5, true, false⟩, ⟨10, false, false⟩) := rfl
theorem normal_swap : exchange ⟨5, false, false⟩ ⟨10, false, false⟩
    = (⟨10, false, false⟩, ⟨5, false, false⟩) := rfl

def fight (aLegal bLegal : Bool) (pa pb : Nat) : Option (Nat × Nat) :=
  if aLegal && bLegal then some (pb, pa) else none   -- damage dealt TO a, TO b

theorem one_illegal_nothing (pa pb : Nat) : fight true false pa pb = none := rfl

end CR.ExchangeFight
