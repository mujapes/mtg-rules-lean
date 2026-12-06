import CR.Prototype
/-!
# 719.3c: "prototyped" is part of what a copy takes
A spell/permanent object = (normal face, prototype face, prototyped flag). A copy takes all three
(copiable values, 707.2 + 719.3c), so a copy of a prototyped spell is prototyped and shows the
alternative characteristics; a copy of a normally cast one shows normal ones.
-/
namespace CR.Proto

structure Obj where
  normal : Face
  proto : Face
  prototyped : Bool

def copyOf (o : Obj) : Obj := { normal := o.normal, proto := o.proto, prototyped := o.prototyped }

def Obj.look (o : Obj) (z : Z) : Face := view o.normal o.proto o.prototyped z

theorem copy_same_look (o : Obj) (z : Z) : (copyOf o).look z = o.look z := rfl

theorem copy_proto_on_stack (o : Obj) (h : o.prototyped = true) : (copyOf o).look .stack = o.proto := by
  simp [Obj.look, copyOf, view, h]

/-- 400.7-style: the copy ceasing on leaving the stack does not matter; a copied card going to gy is normal -/
theorem copy_gy_normal (o : Obj) : (copyOf o).look .gy = o.normal := by simp [Obj.look, copyOf, view]
end CR.Proto
