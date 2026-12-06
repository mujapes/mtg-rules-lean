/-!
# GAPS 161, 195, 212, 215 (one general rule): facts fixed while casting or entering — kickers paid
(702.33), alt cost used e.g. dash (702.109), tribute decision (702.104b), devoured count (702.82b) —
form a RECORD on the object. Resolving a permanent spell carries the spell's record to the
permanent (the one exception, 400.7 / 608.3); every other zone change makes a new object with an
EMPTY record (400.7). ETB/"as long as" checks read only the record.
-/
namespace CR.CastRecord

inductive Fact | kicked (which : Nat) | altCost (name : String) | tributePaid (b : Bool) | devoured (n : Nat)
  deriving DecidableEq

inductive Zone | hand | stack | battlefield | gy | exile | library deriving DecidableEq

structure Obj where
  zone : Zone
  facts : List Fact

/-- the single zone-change rule for records -/
def move (o : Obj) (to : Zone) : Obj :=
  if o.zone = .stack ∧ to = .battlefield then { o with zone := to }
  else ⟨to, []⟩

/-- adding facts during casting / as it enters -/
def note (o : Obj) (f : Fact) : Obj := { o with facts := o.facts ++ [f] }

theorem resolve_keeps (r : List Fact) : (move ⟨.stack, r⟩ .battlefield).facts = r := by simp [move]

theorem other_move_clears (o : Obj) (to : Zone) (h : ¬(o.zone = .stack ∧ to = .battlefield)) :
    (move o to).facts = [] := by simp [move, h]

/-- general: a fact on a permanent came from its own spell (or its own entry), never from an
earlier life of the card: blinking a kicked creature forgets "kicked" -/
theorem blink_forgets (r : List Fact) : (move (move ⟨.battlefield, r⟩ .exile) .battlefield).facts = [] := by
  simp [move]

theorem noted_survives_resolve (o : Obj) (f : Fact) (h : o.zone = .stack) :
    f ∈ (move (note o f) .battlefield).facts := by
  simp [move, note, h]

end CR.CastRecord
