/-!
# GAP 139 (702.6c, 704.5n): "Equip [quality]" restricts only the TARGET of the equip ability.
What the Equipment may stay attached to is the general 704.5n test (a creature you may attach it to),
which never reads the quality. Two separate filters: tgtOK (activation) and stayOK (SBA).
-/
namespace CR.EquipQuality

structure P where
  creature : Bool
  ctrlYou  : Bool
  quals    : List String      -- characteristics the quality can name (types, "legendary", ...)

def tgtOK (quality : Option String) (p : P) : Bool :=
  p.creature && p.ctrlYou && (match quality with | none => true | some q => p.quals.contains q)

def stayOK (p : P) : Bool := p.creature        -- 704.5n: only "is a creature" matters

/-- general: the quality never affects whether it stays attached -/
theorem stay_ignores_quality (p : P) (qs : List String) : stayOK { p with quals := qs } = stayOK p := rfl

/-- general: anything targetable is a legal place to stay, whatever the quality -/
theorem tgt_implies_stay (q : Option String) (p : P) (h : tgtOK q p = true) : stayOK p = true := by
  simp [tgtOK, stayOK] at *; exact h.1.1

/-- losing the quality afterwards keeps it attached (example: equip legendary, lose legendary) -/
example : stayOK ⟨true, true, []⟩ = true ∧ tgtOK (some "legendary") ⟨true, true, []⟩ = false := ⟨rfl, rfl⟩

end CR.EquipQuality
