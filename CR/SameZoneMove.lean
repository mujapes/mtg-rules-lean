/-!
# GAP 49 (400.8/400.10): "moving" an object to the zone it is already in
Engine decision (OWN CALL, no ruling found): same-zone move = same object, no zone-change
event (nothing triggers), but ordered zones may reposition it (library top/bottom).
Only where a rule says so (400.8 exile->exile, 400.10 command->command) is it a new object.
# GAP 50 (400.1/400.2): 8 zone ids, ante included but unused. GAP 48: text garble, n/a.
-/
namespace CR.SameZoneMove

inductive Zone | library | hand | battlefield | graveyard | stack | exile | command | ante
  deriving DecidableEq

def newObjectRule : Zone → Bool
  | .exile | .command => true
  | _ => false

structure Res where
  newObject : Bool
  zoneChangeEvent : Bool

def move (src dst : Zone) : Res :=
  if src = dst then ⟨newObjectRule dst, false⟩ else ⟨true, true⟩

theorem gy_to_gy_noop : move .graveyard .graveyard = ⟨false, false⟩ := rfl
theorem exile_to_exile_new : (move .exile .exile).newObject = true := rfl
theorem same_zone_no_trigger (z : Zone) : (move z z).zoneChangeEvent = false := by
  simp [move]

end CR.SameZoneMove
