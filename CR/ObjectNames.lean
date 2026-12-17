import CR.CovW0_K13

/-! # 201.2: the current names of a game object -/

namespace CR.ObjectNames
open CR.Gm CR.GameValid

private def namesOfRoom (o : GO) : List Nat :=
  (CR.RoomStack.unlockedDoors o).map (·.name)

/-- 709.4c: when the combined split profile is in use, the card
contributes every printed type and every printed ability of both halves. -/
abbrev splitPrintedTypes := CR.Gm.splitPrintedTypes

def splitPrintedAbilities {α : Type} (lookup : Nat → List α) (left right : CR.SB.Perm) : List α :=
  lookup left.name ++ lookup right.name

theorem split_printed_type (left right : TyV) (kind : Nat) :
    (splitPrintedTypes left right).ctype.testBit kind = true ↔
      left.ctype.testBit kind = true ∨ right.ctype.testBit kind = true := by
  simp [splitPrintedTypes, CR.Gm.splitPrintedTypes, Nat.testBit_or]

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
      let combined := splitPrintedTypes (printedTypes g.tbase left) (printedTypes g.tbase right)
      { g with tbase := fun name => if name = normal.name then combined else g.tbase name }
    else g
  | _, _ => g

theorem registered_split_type (g : Game) (o : GO) (normal left right : CR.SB.Perm)
    (rest : List CR.SB.Perm) (layout : o.lay = Lay.split)
    (normalFace : o.nrm = some normal) (alternatives : o.alt = left :: right :: rest) :
    (registerSplitProfiles g o).tbase normal.name =
      splitPrintedTypes (printedTypes g.tbase left) (printedTypes g.tbase right) := by
  simp [registerSplitProfiles, layout, normalFace, alternatives]

theorem registered_fused_type (g : Game) (o : GO) (normal left right : CR.SB.Perm)
    (layout : o.lay = Lay.fuse) (normalFace : o.nrm = some normal)
    (halves : o.alt = [left, right]) :
    (registerSplitProfiles g o).tbase normal.name =
      splitPrintedTypes (printedTypes g.tbase left) (printedTypes g.tbase right) := by
  simp [registerSplitProfiles, layout, normalFace, halves]

def nameSettingTag : Nat := 201

private def nameSettingRow (g : Game) (id : Nat) : List Int → Option (List Nat)
  | target :: through :: names =>
    if target == (id : Int) && lsLive g through then some (names.map Int.toNat) else none
  | _ => none

/-- Use the latest live name-setting effect for the current object. -/
def nameSetting (g : Game) (id : Nat) : Option (List Nat) :=
  (g.ext nameSettingTag).findSome? (nameSettingRow g id)

private def setNamesGame (g : Game) (id : Nat) (names : List Nat) (untilCleanup : Bool) : Game :=
  if (objById g id).isSome then
    let through := if untilCleanup then (g.cleanups : Int) else -1
    let row := [(id : Int), through] ++ names.map Int.ofNat
    { g with ext := fun tag => if tag = nameSettingTag then row :: g.ext tag else g.ext tag }
  else g

/-- An effect can replace one or more names without changing which
copiable profile supplies the object's printed abilities. -/
def setNames (id : Nat) (names : List Nat) (untilCleanup : Bool := true) : EffI :=
  .book (fun g => setNamesGame g id names untilCleanup) (fun g => by
    dsimp only
    unfold setNamesGame
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def setName (id name : Nat) (untilCleanup : Bool := true) : EffI :=
  setNames id [name] untilCleanup

theorem nameSetting_setNames (g : Game) (id : Nat) (names : List Nat) (untilCleanup : Bool)
    (present : (objById g id).isSome = true) :
    nameSetting ((setNames id names untilCleanup).run g) id = some names := by
  cases untilCleanup <;>
    simp [setNames, setNamesGame, present, EffI.run, nameSetting, nameSettingRow, lsLive,
      List.map_map, Function.comp_def]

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
    else [(o.prototypeBase.map (·.name)).getD name]
  ((nameSetting g o.p.id).getD active).filter (· != 0)

theorem prototype_keeps_printed_name (g : Game) (o : GO) (normal inset : CR.SB.Perm)
    (layout : o.lay = Lay.prototype) (base : o.nrm = some normal) (alt : o.alt = [inset])
    (usingInset : o.p.name = inset.name) (faceUp : downNow g o.p.id = false)
    (native : l1Hit g o.p.id = false) (unchanged : nameSetting g o.p.id = none)
    (named : normal.name ≠ 0) : names g o = [normal.name] := by
  simp [names, GO.prototypeBase, layout, base, alt, usingInset, faceUp,
    native, unchanged, named, Lay.prototype, Lay.split, Lay.fuse]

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

theorem face_down_has_no_name (g : Game) (o : GO) (down : downNow g o.p.id = true)
    (unchanged : nameSetting g o.p.id = none) :
    names g o = [] := by
  simp [names, down, unchanged]

theorem split_card_has_both_names (g : Game) (o : GO)
    (up : downNow g o.p.id = false) (ordinary : l1Hit g o.p.id = false)
    (split : o.lay = Lay.split) (elsewhere : o.zone ≠ .stack) (room : onBf o = false)
    (halves : o.alt ≠ []) (unchanged : nameSetting g o.p.id = none) :
    names g o = ((o.alt.take 2).map (·.name)).filter (· != 0) := by
  simp [names, up, ordinary, split, elsewhere, room, halves, unchanged]

/-- The combined fuse profile on the stack keeps both printed names
and supplies both halves to the printed-ability readers. -/
theorem fused_spell_printed_profiles (g : Game) (o : GO) (normal left right : CR.SB.Perm)
    (up : downNow g o.p.id = false) (original : l1Hit g o.p.id = false)
    (stack : o.zone = .stack) (fuse : o.lay = Lay.fuse) (profile : o.nrm = some normal)
    (combined : o.p.name = normal.name) (halves : o.alt = [left, right])
    (unchanged : nameSetting g o.p.id = none) :
    names g o = [left.name, right.name].filter (· != 0) ∧
      splitAbilityNames g o = some [left.name, right.name] := by
  rw [names, l1_plain g o.p original]
  simp [up, original, stack, fuse, profile, combined, halves, unchanged,
    splitAbilityNames, Lay.fuse, Lay.split]

/-- 612.8: a name-setting effect replaces every previous name. -/
theorem setName_only (g : Game) (o : GO) (name : Nat) (untilCleanup : Bool)
    (present : (objById g o.p.id).isSome = true) (nonzero : name ≠ 0) :
    names ((setName o.p.id name untilCleanup).run g) o = [name] := by
  simp [names, setName, nameSetting_setNames g o.p.id [name] untilCleanup present, nonzero]

theorem setNames_keeps_objects (g : Game) (id : Nat) (names : List Nat) (untilCleanup : Bool) :
    ((setNames id names untilCleanup).run g).objs = g.objs := by
  simp only [setNames, EffI.run, setNamesGame]
  split <;> rfl

example :
    let p : CR.SB.Perm :=
      { id := 1, ctrl := 0, name := 12, tough := 2, damage := 0, dt := false, legend := false }
    let o : GO := { zone := .battlefield, p }
    let original : Game := { objs := [o], pls := [], fresh := 2 }
    let first := (setNames 1 [13, 14] false).run original
    let latest := (setName 1 15).run first
    (names latest o, names { latest with cleanups := 1 } o, latest.objs.map (·.p.name)) =
      ([15], [13, 14], [12]) := by decide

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

/-- A name used as a self-reference is relative to the object that
has the ability. A captured reference belongs to the specific grant source. -/
inductive AbilityNameSubject where
  | self
  | captured (source : Nat)
deriving DecidableEq

/-- Compile a name token already identified as a possible self-reference
using the printed full name and its recorded short forms. -/
def compileSelfName (printed : String) (shortForms : List String) (word : String) :
    Option AbilityNameSubject :=
  if word == printed || shortForms.contains word then some .self else none

theorem compileSelfName_short (printed : String) (aliases : List String) (word : String)
    (short : word ∈ aliases) : compileSelfName printed aliases word = some .self := by
  simp [compileSelfName, short]

def AbilityNameSubject.id (subject : AbilityNameSubject) (bearer : Nat) : Nat :=
  match subject with
  | .self => bearer
  | .captured source => source

/-- Resolve the compiled source name by identity at effect time, even
if its current name has changed or another card has the original name. -/
def withAbilityNameSubject (subject : AbilityNameSubject) (bearer : Nat)
    (effect : Nat → EffI) : EffI :=
  let id := subject.id bearer
  .look (fun g => if (objById g id).isSome then 1 else 0) fun present =>
    if present = 1 then effect id else .prims 0 []

theorem withAbilityNameSubject_self (g : Game) (bearer : Nat) (effect : Nat → EffI)
    (present : (objById g bearer).isSome = true) :
    (withAbilityNameSubject .self bearer effect).run g = (effect bearer).run g := by
  simp [withAbilityNameSubject, AbilityNameSubject.id, EffI.run, present]

theorem withAbilityNameSubject_captured (g : Game) (source bearer : Nat) (effect : Nat → EffI)
    (present : (objById g source).isSome = true) :
    (withAbilityNameSubject (.captured source) bearer effect).run g = (effect source).run g := by
  simp [withAbilityNameSubject, AbilityNameSubject.id, EffI.run, present]

theorem withAbilityNameSubject_missing (g : Game) (subject : AbilityNameSubject) (bearer : Nat)
    (effect : Nat → EffI) (gone : objById g (subject.id bearer) = none) :
    (withAbilityNameSubject subject bearer effect).run g = g := by
  simp [withAbilityNameSubject, EffI.run, gone, runPrims]

/-- Only the specific movement performed by this ability can update an
inherited source reference, and only while its public successor exists. -/
def publicNamedSuccessor (g : Game) (source : Nat) (events : List Event) : Option Nat :=
  events.findSome? fun
    | .zone old fresh origin destination =>
      if old == source && origin != destination && publicZ destination &&
          (objById g fresh).any (fun o => o.zone == destination)
      then some fresh else none
    | _ => none

def moveCapturedNameSource (source : Nat) (destination : Zone)
    (next : AbilityNameSubject → EffI) : EffI :=
  .look (fun g => g.evs.length) fun cursor =>
    .seq (.move source destination)
      (.look (fun g => (publicNamedSuccessor g source (g.evs.drop cursor)).getD source)
        (fun id => next (.captured id)))

theorem publicNamedSuccessor_found (g : Game) (source fresh : Nat) (origin destination : Zone)
    (different : origin ≠ destination) (visible : publicZ destination = true)
    (present : (objById g fresh).any (fun o => o.zone == destination) = true) :
    publicNamedSuccessor g source [.zone source fresh origin destination] = some fresh := by
  simp [publicNamedSuccessor, different, visible, present]

theorem publicNamedSuccessor_hidden (g : Game) (source fresh : Nat) (origin destination : Zone)
    (privateZone : publicZ destination = false) :
    publicNamedSuccessor g source [.zone source fresh origin destination] = none := by
  simp [publicNamedSuccessor, privateZone]

#guard
  let card (id name : Nat) : GO :=
    let p : SB.Perm :=
      { id := id, ctrl := 0, name := name, power := 1, tough := 2, damage := 0, dt := false
        legend := false, creatureOrBattle := true }
    { zone := .battlefield, p := p }
  let g : Game := { objs := [card 1 5, card 2 5, card 3 7], pls := [], fresh := 4 }
  let renamed := (setName 1 8).run g
  let self := compileSelfName "Aster the Bold" ["Aster"] "Aster"
  let useSelf := self.any fun subject =>
    let after := (withAbilityNameSubject subject 3 (fun id => .tap id true)).run renamed
    (objById after 3).any (·.p.tapped) && !(objById after 1).any (·.p.tapped)
  let bound := (withAbilityNameSubject (.captured 1) 3 (fun id => .tap id true)).run renamed
  let gone := (EffI.leave 1 .graveyard).run renamed
  let missed := (withAbilityNameSubject (.captured 1) 3 (fun id => .tap id true)).run gone
  let moveAndFollow := fun zone =>
    (CR.ReplGame.replT (moveCapturedNameSource 1 zone fun subject =>
      withAbilityNameSubject subject 3 (fun id => .move id .exile))).run renamed
  let publicMove := moveAndFollow .graveyard
  let hiddenMove := moveAndFollow .hand
  useSelf && (objById bound 1).any (·.p.tapped) && !(objById bound 2).any (·.p.tapped) &&
    !(objById missed 2).any (·.p.tapped) &&
    (objById publicMove 5).any (fun o => o.zone == .exile) &&
    (objById hiddenMove 4).any (fun o => o.zone == .hand) && (objById hiddenMove 5).isNone

end CR.ObjectNames
