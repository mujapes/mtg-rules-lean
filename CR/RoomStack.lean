import CR.GameValidStackP3

/-! # 709.5 Rooms and their shared type line -/
namespace CR.RoomStack
open CR CR.Gm CR.GameValidStack

/-- The two door profiles exist independently of which door's
characteristics the spell is using. Both use the card's shared type line. -/
def roomDoors (o : GO) : List SB.Perm :=
  let shared := o.nrm.getD o.p
  (o.alt.take 2).map fun door =>
    { door with
      ctype := shared.ctype
      creatureOrBattle := shared.creatureOrBattle
      subs := shared.subs
      tyP := shared.tyP }

def doorAt (o : GO) (side : Nat) : Option SB.Perm := (roomDoors o)[side]?

/-- 709.5: the printed names, mana costs, and rules text of a Room
on the battlefield come from the unlocked doors. -/
def unlockedDoors (o : GO) : List SB.Perm :=
  ([roomLeftUnlocked, roomRightUnlocked].zip (roomDoors o)).filterMap fun (door, profile) =>
    if o.p.des.contains door then some profile else none

def roomRulesText {α : Type} (lookup : Nat → List α) (o : GO) : List α :=
  (unlockedDoors o).flatMap (fun face => lookup face.name)

theorem room_locked_rules_text_empty {α : Type} (lookup : Nat → List α) (o : GO)
    (left : o.p.des.contains roomLeftUnlocked = false)
    (right : o.p.des.contains roomRightUnlocked = false) :
    roomRulesText lookup o = [] := by
  have leftLocked : roomLeftUnlocked ∉ o.p.des := by simpa using left
  have rightLocked : roomRightUnlocked ∉ o.p.des := by simpa using right
  unfold roomRulesText unlockedDoors
  cases roomDoors o with
  | nil => rfl
  | cons first rest => cases rest <;> simp [leftLocked, rightLocked]

theorem room_door_shared_type_line (o : GO) (side : Nat) (door : SB.Perm)
    (found : doorAt o side = some door) :
    let shared := o.nrm.getD o.p
    (door.ctype, door.subs, door.tyP) = (shared.ctype, shared.subs, shared.tyP) := by
  simp only [doorAt, roomDoors, List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨_, _, rfl⟩ := found
  rfl

theorem room_cast_retains_doors (o : GO) (side : Nat) (shared : o.nrm.isSome = true) :
    roomDoors (o.showAlt side) = roomDoors o := by
  unfold GO.showAlt
  split <;> cases hn : o.nrm <;> simp_all [roomDoors]

/-- 709.5b: a face-up Room spell copy retains both doors independently
of the face currently supplying its spell characteristics. -/
theorem room_spell_copy_doors (s : WG) (c : Option Nat) (o : GO)
    (up : downNow s.g o.p.id = false) (shared : o.nrm.isSome = true) :
    roomDoors (spellCopyObject s c o) = roomDoors o := by
  cases hn : o.nrm <;> simp_all [roomDoors, spellCopyObject]

theorem room_enters_from_elsewhere_locked (g : Game) (o : GO) (p : SB.Perm)
    (layout : o.lay = Lay.split) (normal : o.nrm.isSome = true) (permanent : p.nonperm = false)
    (visible : faceDownEntry g o = false) (origin : o.zone ≠ .stack) :
    (entO g o .battlefield p).des.contains roomLeftUnlocked = false ∧
      (entO g o .battlefield p).des.contains roomRightUnlocked = false := by
  have lr : roomLeftUnlocked ≠ roomRightUnlocked := by decide
  simp [entO, roomEntryDesignations, stripRoomDesignations, layout, normal, permanent, visible, origin, lr, Ne.symm lr]

theorem room_enters_from_left_spell (g : Game) (o : GO) (p : SB.Perm)
    (layout : o.lay = Lay.split) (normal : o.nrm.isSome = true) (permanent : p.nonperm = false)
    (visible : faceDownEntry g o = false) (origin : o.zone = .stack)
    (castDoor : o.alt[0]?.any (fun door => door.name == o.p.name) = true) :
    (entO g o .battlefield p).des.contains roomLeftUnlocked = true ∧
      (entO g o .battlefield p).des.contains roomRightUnlocked = false := by
  have lr : roomLeftUnlocked ≠ roomRightUnlocked := by decide
  simp [entO, roomEntryDesignations, stripRoomDesignations, layout, normal, permanent, visible, origin, castDoor, lr, Ne.symm lr]

theorem room_enters_from_right_spell (g : Game) (o : GO) (p : SB.Perm)
    (layout : o.lay = Lay.split) (normal : o.nrm.isSome = true) (permanent : p.nonperm = false)
    (visible : faceDownEntry g o = false) (origin : o.zone = .stack)
    (castLeft : o.alt[0]?.any (fun door => door.name == o.p.name) = false)
    (castRight : o.alt[1]?.any (fun door => door.name == o.p.name) = true) :
    (entO g o .battlefield p).des.contains roomLeftUnlocked = false ∧
      (entO g o .battlefield p).des.contains roomRightUnlocked = true := by
  have lr : roomLeftUnlocked ≠ roomRightUnlocked := by decide
  simp [entO, roomEntryDesignations, stripRoomDesignations, layout, normal, permanent, visible, origin, castLeft, castRight,
    lr, Ne.symm lr]

private def roomExample : GO :=
  let face : SB.Perm :=
    { id := 0, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := 1,
      ctype := 2 ^ SB.CT.enchantment }
  { zone := .stack, token := false, copy := false, owner := 0,
    lay := Lay.split, p := face, nrm := some { face with name := 3 },
    alt := [face, { face with name := 2 }] }

example :
    let g : Game := { objs := [roomExample.showAlt 2], pls := [], fresh := 1 }
    let settled := moveStackObj g 0 .battlefield
    (settled.objs.head?.map (·.p.des), settled.evs) =
      (some [roomRightUnlocked], [.zone 0 1 .stack .battlefield, .ext 7095 [1, 1]]) := by
  decide

example :
    let room := { roomExample with zone := .battlefield }
    let fullyOpen := { room with p := { room.p with des := [roomLeftUnlocked, roomRightUnlocked] } }
    let g : Game := { objs := [fullyOpen], pls := [] }
    abNow (fun name => [name]) g fullyOpen.p = [1, 2] := by
  dsimp only
  rw [abNow_base _ _ _ rfl (by intro row member; simp [rowsT, stationTypeRows, stationForms, parseStationForm, stationFormRank] at member)]
  decide

example :
    let room := { roomExample with zone := .battlefield }
    let g : Game := { objs := [room], pls := [] }
    abNow (fun name => [name]) g room.p = [] := by
  dsimp only
  rw [abNow_base _ _ _ rfl (by intro row member; simp [rowsT, stationTypeRows, stationForms, parseStationForm, stationFormRank] at member)]
  decide

example :
    let room := roomExample.showAlt 2
    let g : Game := { objs := [room], pls := [] }
    abNow (fun name => [name]) g room.p = [2] := by
  dsimp only
  rw [abNow_base _ _ _ rfl (by intro row member; simp [rowsT, stationTypeRows, stationForms, parseStationForm, stationFormRank] at member)]
  decide

example :
    let room := { roomExample with zone := .battlefield }
    let openRight := { room with p := { room.p with des := [roomRightUnlocked] } }
    let g : Game := { objs := [openRight], pls := [], trgT := fun _ => [fun _ _ => true] }
    splitTriggerPairs g openRight (UNow.cvOf g.tbase g openRight) = [(2, 0)] := by decide

private def resolvingAbilityExample : Game :=
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 10, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  { objs := [{ zone := .stack, p := p }], pls := [], fresh := 2
    ext := fun tag => if tag = resolvingAbilityGrantTag then [[1, 99, 0, 1, -1]] else [] }

/-- The resolving spell’s registered ability is installed on the new
permanent, and a move elsewhere does not install it. -/
theorem stack_entry_inherits_ability_grant :
    (moveStackObj resolvingAbilityExample 1 .battlefield).ext lsTag =
      [[2, abRk, 0, 99, 1, -1, 0]] ∧
    (moveStackObj resolvingAbilityExample 1 .graveyard).ext lsTag = [] := by
  decide

end CR.RoomStack
