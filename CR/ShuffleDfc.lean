/-!
# GAP 109 (701.24c-f): a shuffle instruction always produces a shuffle event (even with 0-1 cards);
N simultaneous shuffles = N events.
# GAP 110 (701.27d): "is a double-faced card" is a PHYSICAL bit, not copiable:
a Clone copying a DFC can't transform; a DFC that copies a non-DFC still can.
# GAP 111 (701.27g/28f): transform-once guard: ability snapshots the object's transform count
when put on the stack; it does nothing if the count changed since.
-/
namespace CR.ShuffleDfc

def shuffleEvents (instrs : List Nat) : Nat := instrs.length   -- each instr = one event, any size

theorem empty_library_still_shuffles : shuffleEvents [0] = 1 := rfl

structure Obj where
  physDfc : Bool       -- not copiable (physical card)
  transforms : Nat     -- times transformed (not copiable)
  name : String := ""  -- copiable

def canTransform (o : Obj) : Bool := o.physDfc

def copyFrom (copier source : Obj) : Obj := { copier with name := source.name }   -- copiable values only
theorem clone_of_dfc_cant : canTransform (copyFrom ⟨false, 0, "Clone"⟩ ⟨true, 0, "Delver"⟩) = false := rfl
theorem clone_takes_name : (copyFrom ⟨false, 0, "Clone"⟩ ⟨true, 0, "Delver"⟩).name = "Delver" := rfl
theorem dfc_copying_still_can : canTransform (copyFrom ⟨true, 0, "Delver"⟩ ⟨false, 0, "Bear"⟩) = true := rfl

def guardedTransform (snapshot : Nat) (o : Obj) : Obj :=
  if o.transforms == snapshot && o.physDfc then { o with transforms := o.transforms + 1 } else o

theorem second_does_nothing : guardedTransform 0 (guardedTransform 0 ⟨true, 0, ""⟩) = ⟨true, 1, ""⟩ := rfl

end CR.ShuffleDfc
