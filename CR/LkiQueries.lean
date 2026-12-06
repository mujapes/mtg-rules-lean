/-!
# GAP 27 (115.9b vs 113.7a / 608.2h): when does a departed object use last known information?
Principle that covers both: a query is EXISTENCE ("is that object still where it was?") or
VALUE ("what was it like?"). Existence reads the current game (gone -> false: targets illegal,
115.9b). Value reads LKI when gone (source info 113.7a, resolution info 608.2h).
So it is one rule with two query kinds, not two opposite defaults.
-/
namespace CR.LkiQueries

structure World where
  present : Bool     -- object still in the zone it was in
  current : Nat      -- a characteristic now (meaningless if gone)
  lki     : Nat      -- same characteristic as it last existed

inductive Q | existence | value

def answer : Q → World → Nat
  | .existence, w => if w.present then 1 else 0
  | .value, w => if w.present then w.current else w.lki

theorem target_gone_illegal (c l : Nat) : answer .existence ⟨false, c, l⟩ = 0 := rfl
theorem value_gone_uses_lki (c l : Nat) : answer .value ⟨false, c, l⟩ = l := rfl
theorem value_present_current (c l : Nat) : answer .value ⟨true, c, l⟩ = c := rfl

end CR.LkiQueries
