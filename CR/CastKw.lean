import CR.GameCopy
import CR.Casting
/-!
# Cast-from-zone keywords as DATA on castFrom (601.3)

Each keyword = (zone it works from, the cost it uses, whether the spell is exiled when it
would leave the stack). No new rules machinery: castFrom + fbDest do the work.
* 702.34  flashback   graveyard, alt cost,                exile after
* 702.81  retrace     graveyard, mana cost (+discard land*), no exile
* 702.133 jump-start  graveyard, mana cost (+discard card*), exile after
* 702.138 escape      graveyard, alt cost (+exile others*), no exile (permanents stay)
* 702.180 harmonize   graveyard, alt cost,                exile after
* 903.8   commander   command zone, cost + tax (Commander.lean)
* hand    ordinary casting (601.3 default)
(*) non-mana additional costs are not modelled yet: listed in HOLES (next: cost = mana + list of actions).
-/
namespace CR.Gm
open CR

inductive CostUse where
  | mana        -- pay the card's mana cost
  | alt (k : Cost)  -- pay this instead (118.9)

structure CastKw where
  zone : Zone
  use  : CostUse
  exileAfter : Bool

def flashbackK (k : Cost) : CastKw := ⟨.graveyard, .alt k, true⟩
def retraceK : CastKw := ⟨.graveyard, .mana, false⟩
def jumpStartK : CastKw := ⟨.graveyard, .mana, true⟩
def escapeK (k : Cost) : CastKw := ⟨.graveyard, .alt k, false⟩
def harmonizeK (k : Cost) : CastKw := ⟨.graveyard, .alt k, true⟩

def kwCost (cost : Nat → Cost) (n : Nat) : CostUse → Cost
  | .mana => cost n
  | .alt k => k

/-- the permission for castFrom: hand always (mana cost); other zones only via a keyword -/
def permKw (cost : Nat → Cost) (kws : Nat → List CastKw) (z : Zone) (n : Nat) : Option Cost :=
  if z = .hand then some (cost n) else
  ((kws n).find? (·.zone == z)).map fun k => kwCost cost n k.use

/-- 601.3: a card with no keyword for that zone can't be cast from it -/
theorem permKw_none (cost kws) (z : Zone) (n : Nat) (hz : z ≠ .hand) (h : ∀ k ∈ kws n, k.zone ≠ z) :
    permKw cost kws z n = none := by
  unfold permKw; rw [if_neg hz]
  have : (kws n).find? (·.zone == z) = none := by
    apply List.find?_eq_none.mpr; intro k hk; simpa using h k hk
  rw [this]; rfl

/-- with no keywords, castFrom over permKw = ordinary hand casting only -/
theorem permKw_plain (cost) (z : Zone) (n : Nat) (hz : z ≠ .hand) : permKw cost (fun _ => []) z n = none := by
  simp [permKw, hz]

theorem permKw_hand (cost kws) (n : Nat) : permKw cost kws .hand n = some (cost n) := by simp [permKw]

/-- flashback through the keyword table gives exactly its alternative cost -/
theorem permKw_flashback (cost) (k : Cost) (n : Nat) :
    permKw cost (fun _ => [flashbackK k]) .graveyard n = some k := by
  simp [permKw, flashbackK, List.find?, kwCost]

end CR.Gm
