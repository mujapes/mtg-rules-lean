import CR.LkiQueries
/-!
# GAP 167 (702.40a): storm = fold over the per-turn log (CR/TurnLog rule): casts logged BEFORE
storm's spell, any player.
# GAP 169 (702.43a), GAP 205 (702.97a): modular counters and scavenge power are VALUE queries on
a departed object -> LKI (CR/LkiQueries rule), never the current (meaningless) state.
-/
namespace CR.LogLkiUses

inductive Ev | cast (player spell : Nat) | other deriving DecidableEq

def castsBefore : List Ev → Nat → Nat
  | [], _ => 0
  | .cast _ s :: rest, me => if s == me then 0 else 1 + castsBefore rest me
  | .other :: rest, me => castsBefore rest me

theorem storm_first_cast (p me : Nat) (rest) : castsBefore (.cast p me :: rest) me = 0 := by
  simp [castsBefore]
theorem storm_counts_any_player (p s me : Nat) (h : s ≠ me) (rest) :
    castsBefore (.cast p s :: rest) me = 1 + castsBefore rest me := by
  simp [castsBefore, h]
theorem storm_ignores_later (pre : List Ev) (p me : Nat) (post post' : List Ev) :
    castsBefore (pre ++ .cast p me :: post) me = castsBefore (pre ++ .cast p me :: post') me := by
  induction pre with
  | nil => simp [castsBefore]
  | cons e es ih => cases e <;> simp_all [castsBefore]

open CR.LkiQueries in
theorem modular_scavenge_lki (cur lki : Nat) : answer .value ⟨false, cur, lki⟩ = lki := rfl

end CR.LogLkiUses
