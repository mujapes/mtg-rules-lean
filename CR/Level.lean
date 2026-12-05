/-!
# 702.87 level up / 711 leveler cards
* level up [cost]: put a level counter on this; sorcery speed (702.87a)
* 711.2 striation bands "LEVEL a-b" / "LEVEL c+": a permanent with k level counters has the
  abilities/P/T of the band containing k, else the top section (printed, below the first band)
Bands = list of (low, high option, value), sorted; the highest matching band wins.
-/
namespace CR.Lvl

structure Band where
  low : Nat
  high : Option Nat
  val : Nat

def inBand (k : Nat) (b : Band) : Bool := decide (b.low ≤ k) && (match b.high with | some h => decide (k ≤ h) | none => true)

/-- characteristics with k level counters; `base` = printed top section -/
def charsAt (base : Nat) (bands : List Band) (k : Nat) : Nat :=
  match (bands.filter (inBand k)).getLast? with | some b => b.val | none => base

theorem no_counters (base : Nat) (bands : List Band) (h : ∀ b ∈ bands, 1 ≤ b.low) : charsAt base bands 0 = base := by
  have : bands.filter (inBand 0) = [] := by
    apply List.filter_eq_nil_iff.mpr; intro b hb; have := h b hb; simp [inBand]; omega
  simp [charsAt, this]

/-- an open-ended top band applies to every level from its low on (if nothing later matches) -/
theorem top_band (base : Nat) (bands : List Band) (b : Band) (k : Nat) (hb : b.high = none) (hk : b.low ≤ k) :
    charsAt base (bands ++ [b]) k = b.val := by
  have : inBand k b = true := by simp [inBand, hb, hk]
  simp [charsAt, List.filter_append, this]
end CR.Lvl
