import CR.TransformCan
/-!
# R112: 701.27a-e / 701.28a on the machine's transform effect (a LEAF)

Restates the standalone `CR.Transform` model's rules on the loop's own effect
`TransformFace.transformWithComponents (TransformCan.canTF dfc face isIS) face i`.
-/
namespace CR.TransformM
open CR CR.Gm CR.GameValid CR.TransformLoop CR.TransformFace CR.TransformCan

abbrev tf (dfc : Nat → Bool) (face : Nat → Bool → Option FaceC) (isIS : FaceC → Bool) (i : Nat) : EffI :=
  transformWithComponents (canTF dfc face isIS) face i

/-- THEOREM (701.27a, 701.28a): a double-faced permanent whose other face is not an instant/sorcery face
is turned over: the face up afterwards is the other one -/
theorem tf_turns_over (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = true)
    (hi : ∀ f, nextFace face g i = some f → isIS f = false) (hu : faceTurnPermitted g i = true)
    (bound : dayNightTransformLocked g i = false)
    (single : hasTransformComponents g i = false) :
    backUp ((tf dfc face isIS i).run g) i = !backUp g i := by
  rw [tf, transformWithComponents_single _ _ _ _ _ single]
  have h := (turns dfc face isIS g i nm hn hd hi hu bound).1
  have e : backUp ((transformF (canTF dfc face isIS) face i).run g) i = backUp (turnOverG true g i) i := by
    unfold backUp; rw [h]
  rw [e, backUp_turn]

/-- 701.27c, 701.28b: transforming preserves every object's identity and zone. -/
theorem tf_same_object (dfc face isIS i) (g : Game) :
    ((tf dfc face isIS i).run g).objs.map (fun o => (o.p.id, o.zone)) =
      g.objs.map (fun o => (o.p.id, o.zone)) := transformWithComponents_ids _ _ _ _ false

/-- 701.27b: transforming leaves face-down status unchanged. -/
theorem tf_not_face (dfc face isIS i) (g : Game) :
    ((tf dfc face isIS i).run g).down = g.down := transformWithComponents_down _ _ _ _ false

/-- THEOREM (701.27d): a permanent that is not double-faced: nothing happens -/
theorem tf_not_dfc (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = false)
    (single : hasTransformComponents g i = false) :
    (tf dfc face isIS i).run g = g := by
  rw [tf, transformWithComponents_single _ _ _ _ _ single]
  exact not_dfc dfc face isIS g i nm hn hd

/-- THEOREM (701.27e): the face it would turn to is an instant or sorcery face: nothing happens -/
theorem tf_to_instant (dfc face isIS) (g : Game) (i : Nat) (f : FaceC) (hf : nextFace face g i = some f) (hi : isIS f = true)
    (single : hasTransformComponents g i = false) :
    (tf dfc face isIS i).run g = g := by
  rw [tf, transformWithComponents_single _ _ _ _ _ single]
  exact to_instant dfc face isIS g i f hf hi

end CR.TransformM
