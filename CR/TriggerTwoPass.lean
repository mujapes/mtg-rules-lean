/-!
# GAP 64 (117.5 vs 603.3b): putting triggers on the stack is two-pass (603.3b refines 117.5)
Pass 1: triggers whose condition is NOT "another ability triggered"; pass 2: the rest
(which may have triggered on pass-1 triggers). Engine uses 603.3b.
# GAP 66 (603.2f): "visible to all players" = in a public zone, face up, at some moment of the event.
# GAP 65: covered by Immediate2.lean (settle after every atomic event, step 235).
-/
namespace CR.TriggerTwoPass

structure Trig where
  id : Nat
  onTrigger : Bool   -- condition is "an ability triggers"

def order (ts : List Trig) : List Trig :=
  ts.filter (fun t => !t.onTrigger) ++ ts.filter (·.onTrigger)

theorem meta_last : order [⟨1, true⟩, ⟨2, false⟩] = [⟨2, false⟩, ⟨1, true⟩] := rfl

theorem perm_len (ts : List Trig) : (order ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons h t ih =>
    simp only [order, List.filter_cons, List.length_append] at *
    cases h.onTrigger <;> simp <;> omega

def visibleToAll (publicZone faceUp : Bool) : Bool := publicZone && faceUp

theorem revealed_to_one_not : visibleToAll false true = false := rfl

end CR.TriggerTwoPass
