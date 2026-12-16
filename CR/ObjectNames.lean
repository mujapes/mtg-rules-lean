import CR.CovW0_K13

/-! # 201.2: the current names of a game object -/

namespace CR.ObjectNames
open CR.Gm

private def namesOfRoom (o : GO) : List Nat :=
  (CR.RoomStack.unlockedDoors o).map (·.name)

/-- 709.4c: when the combined split profile is in use, the card
contributes every printed type and every printed ability of both halves. -/
def splitPrintedTypes (left right : TyV) : TyV :=
  ⟨left.ctype ||| right.ctype, left.cre || right.cre, (left.subs ++ right.subs).eraseDups⟩

def splitPrintedAbilities {α : Type} (lookup : Nat → List α) (left right : CR.SB.Perm) : List α :=
  lookup left.name ++ lookup right.name

theorem split_printed_type (left right : TyV) (kind : Nat) :
    (splitPrintedTypes left right).ctype.testBit kind = true ↔
      left.ctype.testBit kind = true ∨ right.ctype.testBit kind = true := by
  simp [splitPrintedTypes, Nat.testBit_or]

theorem split_printed_ability {α : Type} (lookup : Nat → List α) (left right : CR.SB.Perm)
    (ability : α) : ability ∈ splitPrintedAbilities lookup left right ↔
      ability ∈ lookup left.name ∨ ability ∈ lookup right.name := by
  simp [splitPrintedAbilities]

/-- Register the combined printed characteristics under the split
card's shared profile, preserving the separate profiles for casting. -/
def registerSplitProfiles (g : Game) (o : GO) : Game :=
  match o.nrm, o.alt with
  | some normal, left :: right :: _ =>
    if o.lay == Lay.split || o.lay == Lay.fuse then
      let combined := splitPrintedTypes (g.tbase left.name) (g.tbase right.name)
      { g with tbase := fun name => if name = normal.name then combined else g.tbase name }
    else g
  | _, _ => g

theorem registered_split_type (g : Game) (o : GO) (normal left right : CR.SB.Perm)
    (rest : List CR.SB.Perm) (layout : o.lay = Lay.split)
    (normalFace : o.nrm = some normal) (alternatives : o.alt = left :: right :: rest) :
    (registerSplitProfiles g o).tbase normal.name =
      splitPrintedTypes (g.tbase left.name) (g.tbase right.name) := by
  simp [registerSplitProfiles, layout, normalFace, alternatives]

/-- A split card outside the stack offers both names. A split spell uses
the cast half unless it was fused. An unlocked Room supplies the names
of its open doors, and a face-down object has no name. -/
def names (g : Game) (o : GO) : List Nat :=
  let name := (l1 g o.p).name
  let combined := (o.nrm.getD (o.cvo.getD o.p)).name
  let halves := (o.alt.take 2).map (·.name)
  let active :=
    if downNow g o.p.id then []
    else if l1Hit g o.p.id then [name]
    else if o.lay == Lay.split && onBf o then namesOfRoom o
    else if (o.lay == Lay.split || o.lay == Lay.fuse) && !halves.isEmpty &&
        (o.zone != .stack || (o.lay == Lay.fuse && name == combined)) then halves
    else [name]
  active.filter (· != 0)

def named (g : Game) (o : GO) (name : Nat) : Bool :=
  (names g o).any (fun candidate => namesMatch g candidate name)

def sameName (g : Game) (a b : GO) : Bool :=
  (names g a).any (fun name => named g b name)

/-- The first object must itself have a name. An unnamed object in the
comparison group does not create a match. -/
def differentName (g : Game) (a : GO) (others : List GO) : Bool :=
  !(names g a).isEmpty && !others.any (sameName g a)

/-- Every member must have a name, and every pair must have disjoint names. -/
def allDifferent (g : Game) : List GO → Bool
  | [] => true
  | first :: rest => differentName g first rest && allDifferent g rest

theorem face_down_has_no_name (g : Game) (o : GO) (down : downNow g o.p.id = true) :
    names g o = [] := by
  simp [names, down]

theorem split_card_has_both_names (g : Game) (o : GO)
    (up : downNow g o.p.id = false) (ordinary : l1Hit g o.p.id = false)
    (split : o.lay = Lay.split) (elsewhere : o.zone ≠ .stack) (room : onBf o = false)
    (halves : o.alt ≠ []) :
    names g o = ((o.alt.take 2).map (·.name)).filter (· != 0) := by
  simp [names, up, ordinary, split, elsewhere, room, halves]

theorem matches_each_name (g : Game) (a b : GO) (left right : Nat)
    (inA : left ∈ names g a) (inB : right ∈ names g b)
    (equivalent : namesMatch g right left = true) : sameName g a b = true :=
  List.any_eq_true.mpr ⟨left, inA, List.any_eq_true.mpr ⟨right, inB, equivalent⟩⟩

theorem unnamed_first_has_no_distinct_name (g : Game) (a : GO) (others : List GO)
    (unnamed : names g a = []) : differentName g a others = false := by
  simp [differentName, unnamed]

theorem named_differs_from_unnamed (g : Game) (a b : GO)
    (namedA : names g a ≠ []) (unnamedB : names g b = []) : differentName g a [b] = true := by
  simp [differentName, sameName, named, namedA, unnamedB]

theorem unnamed_member_prevents_all_different (g : Game) (objects : List GO) (a : GO)
    (present : a ∈ objects) (unnamed : names g a = []) : allDifferent g objects = false := by
  induction objects with
  | nil => simp at present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with eq | remaining
    · subst first
      simp [allDifferent, differentName, unnamed]
    · simp [allDifferent, ih remaining]

end CR.ObjectNames
