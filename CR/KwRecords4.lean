/-!
# GAP 178 (702.54a): bloodthirst reads a per-turn tally of damage dealt to each opponent.
# GAP 179 (702.55b-c): haunt: exiled card stores a link; its trigger works from exile on that link.
# GAP 180 (702.56b): replicate: copies = number of times the replicate cost was paid.
# GAP 181 (702.57b): forecast: at most once per turn per card, only in its owner's upkeep.
-/
namespace CR.KwRecords4

-- 178: tally = list of (player, amount) damage events this turn; reset each turn
def dealtTo (log : List (Nat × Nat)) (p : Nat) : Nat := ((log.filter (·.1 == p)).map (·.2)).foldr (· + ·) 0
def bloodthirsty (log : List (Nat × Nat)) (opps : List Nat) : Bool := opps.any (fun o => dealtTo log o > 0)
theorem bt_fresh_turn (opps : List Nat) : bloodthirsty [] opps = false := by simp [bloodthirsty, dealtTo]
theorem bt_after_hit (log) (o : Nat) (opps : List Nat) (ho : o ∈ opps) (n : Nat) (hn : n > 0) :
    bloodthirsty ((o, n) :: log) opps = true := by
  simp [bloodthirsty, List.any_eq_true]
  exact ⟨o, ho, by simp [dealtTo, List.filter]; omega⟩

-- 179: haunt link is a stored id; whether the target is still a creature is not consulted
structure Haunt where
  card : Nat
  link : Nat
def hauntFires (h : Haunt) (died : Nat) : Bool := h.link == died
theorem haunt_link (h : Haunt) : hauntFires h h.link = true := by simp [hauntFires]

-- 180
def replicateCopies (paid : Nat) : List Unit := List.replicate paid ()
theorem replicate_count (k : Nat) : (replicateCopies k).length = k := by simp [replicateCopies]

-- 181: activation log of (turn, card)
def forecastOK (log : List (Nat × Nat)) (turn card : Nat) (ownerUpkeep : Bool) : Bool :=
  ownerUpkeep && !log.contains (turn, card)
theorem forecast_once (log) (t c : Nat) (u : Bool) : forecastOK ((t, c) :: log) t c u = false := by
  simp [forecastOK]
theorem forecast_needs_upkeep (log) (t c : Nat) : forecastOK log t c false = false := rfl

end CR.KwRecords4
