/-!
# GAP 207 (702.100a-c, 603.4): evolve checks "greater P or T" at trigger AND at resolution;
any comparison with a noncreature is false.
# GAP 208 (702.101a): extort gain = total life ACTUALLY lost (after replacements), summed.
# GAP 209 (702.102c-d): fused: left half resolves fully, then right half.
# GAP 210 (702.103e-f): bestow: unattached bestowed Aura becomes a creature instead of going to
the graveyard (exception to 704.5m).
# GAP 211 (702.103d): bestowed casting is checked on the Aura characteristics (not a creature spell).
-/
namespace CR.KwRecords10

-- 207: (isCreature, p, t)
def bigger (a b : Bool × Nat × Nat) : Bool := a.1 && b.1 && (a.2.1 > b.2.1 || a.2.2 > b.2.2)
def evolveResolves (atTrig atRes : Bool) : Bool := atTrig && atRes
theorem evolve_noncreature (p t : Nat) (b : Bool × Nat × Nat) : bigger (false, p, t) b = false := rfl
theorem evolve_recheck (x : Bool) : evolveResolves x false = false := by cases x <;> rfl

-- 208: actual losses per opponent (after replacements; 0 if prevented)
def extortGain (actual : List Nat) : Nat := actual.foldr (· + ·) 0
example : extortGain [1, 0, 1] = 2 := rfl

-- 209
def fuseOrder (left right : List String) : List String := left ++ right
theorem fuse_left_first (l r : List String) : l <+: fuseOrder l r := ⟨r, rfl⟩

-- 210
inductive Fate | graveyard | becomesCreature | stays deriving DecidableEq
def auraSBA (attachedLegal bestowed : Bool) : Fate :=
  if attachedLegal then .stays else if bestowed then .becomesCreature else .graveyard
theorem bestow_survives : auraSBA false true = .becomesCreature := rfl
theorem plain_aura_dies : auraSBA false false = .graveyard := rfl

-- 211
def castTypes (bestowCast : Bool) (printed : List String) : List String :=
  if bestowCast then (printed.filter (· != "Creature")) ++ ["Aura"] else printed
theorem bestow_not_creature_spell (p : List String) : "Creature" ∉ castTypes true p := by
  simp [castTypes]

end CR.KwRecords10
