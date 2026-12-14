import CR.TransformCan
/-!
# R112: 701.27a-e / 701.28a on the machine's transform effect (a LEAF)

Restates the standalone `CR.Transform` model's rules on the loop's own effect
`TransformFace.transformF (TransformCan.canTF dfc face isIS) face i` (an `EffI.book`, run by `EffI.run`).
-/
namespace CR.TransformM
open CR CR.Gm CR.GameValid CR.TransformLoop CR.TransformFace CR.TransformCan

abbrev tf (dfc : Nat → Bool) (face : Nat → Bool → Option FaceC) (isIS : FaceC → Bool) (i : Nat) : EffI :=
  transformF (canTF dfc face isIS) face i

/-- THEOREM (701.27a, 701.28a): a double-faced permanent whose other face is not an instant/sorcery face
is turned over: the face up afterwards is the other one -/
theorem tf_turns_over (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = true)
    (hi : ∀ f, nextFace face g i = some f → isIS f = false) (hu : downNow g i = false) :
    backUp ((tf dfc face isIS i).run g) i = !backUp g i := by
  have h := (turns dfc face isIS g i nm hn hd hi hu).1
  have e : backUp ((tf dfc face isIS i).run g) i = backUp (turnOverG true g i) i := by
    unfold backUp; rw [h]
  rw [e, backUp_turn]

/-- THEOREM (701.27c, 701.28b same object): transforming changes no object and makes no new one -/
theorem tf_same_object (dfc face isIS i) (g : Game) :
    ((tf dfc face isIS i).run g).objs = g.objs ∧ ((tf dfc face isIS i).run g).fresh = g.fresh :=
  ⟨(tfG_book _ face i g).1, by
    change (tfG _ face i g).fresh = g.fresh
    unfold tfG
    split <;> simp⟩

/-- THEOREM (701.27b): transforming is not turning face up or face down: the object records (where
face-down status lives) are untouched and the effect is bookkeeping only -/
theorem tf_not_face (dfc face isIS i) (g : Game) (o : GO) (ho : o ∈ ((tf dfc face isIS i).run g).objs) : o ∈ g.objs := by
  rw [(tf_same_object dfc face isIS i g).1] at ho; exact ho

/-- THEOREM (701.27d): a permanent that is not double-faced: nothing happens -/
theorem tf_not_dfc (dfc face isIS) (g : Game) (i nm : Nat) (hn : nameOf g i = some nm) (hd : dfc nm = false) :
    (tf dfc face isIS i).run g = g := not_dfc dfc face isIS g i nm hn hd

/-- THEOREM (701.27e): the face it would turn to is an instant or sorcery face: nothing happens -/
theorem tf_to_instant (dfc face isIS) (g : Game) (i : Nat) (f : FaceC) (hf : nextFace face g i = some f) (hi : isIS f = true) :
    (tf dfc face isIS i).run g = g := to_instant dfc face isIS g i f hf hi

end CR.TransformM
