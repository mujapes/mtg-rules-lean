import CR.GameValidP3
/-!
# 110.4c: a permanent that loses all its permanent types stays on the battlefield (R17)

"If a permanent somehow loses all its permanent types, it remains on the battlefield. It's still a
permanent." On the real Game: a type-changing effect (EffI.typeC, 613.1d, even "becomes" with no
card type and not a creature) only records the effect in Game.teffs/pteffs; no object moves, so the
permanent keeps its zone (battlefield = permanent, 110.1) whatever types it ends up with.
-/
namespace CR.TypeLoss
open CR CR.Gm CR.GameValid

/-- 613.1d/110.4c: a type-changing effect leaves every object (zone, id, everything) as it was -/
theorem typeC_objs (t : Nat) (st : Bool) (c : Nat) (cr : Bool) (sb : List Nat) (e : Bool)
    (q : Option (Int × Int)) (dr : Nat → Bool) (g : Game) :
    (EffI.run (.typeC t st c cr sb e q dr) g).objs = g.objs := rfl

/-- 110.4c: in particular "t becomes a [no type]" (st = true, no card-type bits, not a creature,
no subtypes) keeps t on the battlefield -/
theorem loses_all_types_stays (t : Nat) (e : Bool) (q : Option (Int × Int)) (dr : Nat → Bool) (g : Game)
    (o : GO) (ho : o ∈ g.objs) (hb : o.zone = .battlefield) :
    o ∈ (EffI.run (.typeC t true 0 false [] e q dr) g).objs ∧ o.zone = .battlefield := by
  rw [typeC_objs]; exact ⟨ho, hb⟩

/-- and the number of objects is unchanged: nothing is put into a graveyard by losing its types -/
theorem typeC_count (t : Nat) (st : Bool) (c : Nat) (cr : Bool) (sb : List Nat) (e : Bool)
    (q : Option (Int × Int)) (dr : Nat → Bool) (g : Game) :
    (EffI.run (.typeC t st c cr sb e q dr) g).objs.length = g.objs.length := by
  rw [typeC_objs]

end CR.TypeLoss
