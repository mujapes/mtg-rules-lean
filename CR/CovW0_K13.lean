import CR.CovW0_K25
import CR.SpecialLater
import CR.RoomStack
/-!
# W0 K13: Room halves (unlock / lock designations) on the machine's designation effect
-/
namespace CR.CovW0_K13
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CovW0_K25

/-- 709.5c: the unlocked designations (printed-designation codes) -/
def leftU : SB.Desig := roomLeftUnlocked
def rightU : SB.Desig := roomRightUnlocked

def hasD (g : Game) (t : Nat) (d : SB.Desig) : Bool := (objAt g t).any (·.p.des.contains d)

def unlockedDoorEvent (target side : Nat) : Event := .ext 7095 [target, side]
def fullyUnlockedEvent (target : Nat) (actor : Option Nat := none) : Event :=
  .ext 7096 ((target : Int) :: actor.toList.map Int.ofNat)

def unlockDoorPat (side : Nat) : GPat := fun source event =>
  match event with
  | .ext 7095 [target, door] => target == (source.p.id : Int) && door == (side : Int)
  | _ => false

theorem unlock_door_pattern (side : Nat) (source : GO) :
    unlockDoorPat side source (unlockedDoorEvent source.p.id side) = true := by
  simp [unlockDoorPat, unlockedDoorEvent]

def fullyUnlockPat (eligible : GO → Nat → Bool) : GPat := fun source event =>
  match event with
  | .ext 7096 [target] | .ext 7096 [target, _] =>
    if 0 ≤ target then eligible source target.toNat else false
  | _ => false

theorem fully_unlock_pattern (eligible : GO → Nat → Bool) (source : GO) (target : Nat) :
    fullyUnlockPat eligible source (fullyUnlockedEvent target) = eligible source target := by
  simp [fullyUnlockPat, fullyUnlockedEvent]

def fullyUnlockedBy (player : Nat) : Event → Bool
  | .ext 7096 [_, actor] => actor == (player : Int)
  | _ => false

theorem fully_unlocked_by_actual_player (target actor player : Nat) :
    fullyUnlockedBy player (fullyUnlockedEvent target (some actor)) = true ↔ actor = player := by
  simp [fullyUnlockedBy, fullyUnlockedEvent] <;> omega

/-- 709.5i: emit the fully unlocked event exactly once per transition,
whether one door or both doors were unlocked by this instruction. -/
def roomUnlockEvents (t : Nat) (left right : Bool) (g : Game) (actor : Option Nat := none) : List Event :=
  if (objAt g t).isNone then [] else
    let wasLeft := hasD g t leftU
    let wasRight := hasD g t rightU
    (if left && !wasLeft then [unlockedDoorEvent t 0] else []) ++
      (if right && !wasRight then [unlockedDoorEvent t 1] else []) ++
      (if !(wasLeft && wasRight) && (wasLeft || left) && (wasRight || right) then
        [fullyUnlockedEvent t actor] else [])

private def unlockDoorChanges (t : Nat) (left right : Bool) (_ : Game) (o : GO) : GO :=
  if onBf o && o.p.id == t then
    let leftSet := if left then desF leftU true o.p else o.p
    let bothSet := if right then desF rightU true leftSet else leftSet
    { o with p := bothSet }
  else o

private theorem unlockDoorChanges_kept (t : Nat) (left right : Bool) (g : Game) :
    Kept (unlockDoorChanges t left right g) := by
  intro o
  unfold unlockDoorChanges
  split
  · cases left <;> cases right <;> simp
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def unlockDoors (t : Nat) (left right : Bool) (actor : Option Nat := none) : EffI :=
  .gen (unlockDoorChanges t left right)
    (fun g => { g with evs := g.evs ++ roomUnlockEvents t left right g actor })
    (unlockDoorChanges_kept t left right)
    (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩)

def unlockEv (t : Nat) (d : SB.Desig) (actor : Option Nat) (g : Game) : Game :=
  if hasD g t d then
    { g with evs := g.evs ++ [unlockedDoorEvent t (if d = leftU then 0 else 1)] ++
        (if (d == leftU || d == rightU) && hasD g t leftU && hasD g t rightU then [fullyUnlockedEvent t actor] else []) }
  else g

/-- 709.5f: unlock a chosen door of the specified Room. -/
def unlockE (t : Nat) (d : SB.Desig) (actor : Option Nat := none) : EffI :=
  .look (fun g => if (objAt g t).isSome && !hasD g t d then 1 else 0)
    (fun ready => if ready = 1 then
      .seq (.desig t d true) (.book (unlockEv t d actor) (fun g => by unfold unlockEv; split <;> exact ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩))
    else .prims t [])

/-- 709.5g: lock half d of t -/
def lockE (t : Nat) (d : SB.Desig) : EffI := .desig t d false

theorem hasD_desig (g : Game) (t : Nat) (d : SB.Desig) (on : Bool) (hp : (objAt g t).isSome) :
    hasD ((EffI.desig t d on).run g) t d = on := by
  simp only [EffI.run, hasD]
  rw [objAt_onObj _ _ _ ?_]
  · cases h : objAt g t with
    | none => simp_all
    | some x => simp only [Option.map_some, Option.any_some]; exact desF_contains d on x.p
  · intro o; simp

theorem unlock_gives (t : Nat) (d : SB.Desig) (g : Game) (hp : (objAt g t).isSome)
    (locked : hasD g t d = false) : hasD ((unlockE t d).run g) t d = true := by
  have set := hasD_desig g t d true hp
  simp only [unlockE, EffI.run, hp, locked, Bool.not_false, Bool.and_self, ite_true]
  unfold unlockEv
  split <;> simpa [hasD, objAt, EffI.run] using set

theorem unlock_one_event (t : Nat) (d : SB.Desig) (g : Game) (hp : (objAt g t).isSome)
    (locked : hasD g t d = false) :
    ((unlockE t d).run g).evs = (unlockEv t d none ((EffI.desig t d true).run g)).evs := by
  simp [unlockE, EffI.run, hp, locked]

/-- Locking a door removes its unlocked designation. -/
theorem lock_removes (t : Nat) (d : SB.Desig) (g : Game) (hp : (objAt g t).isSome) :
    hasD ((lockE t d).run g) t d = false := hasD_desig g t d false hp

theorem unlock_event (t : Nat) (left right : Bool) (g : Game) :
    ((unlockDoors t left right).run g).evs = g.evs ++ roomUnlockEvents t left right g := rfl

theorem fully_unlocking_both (t : Nat) (g : Game) (present : (objAt g t).isNone = false)
    (left : hasD g t leftU = false) (right : hasD g t rightU = false) :
    ((unlockDoors t true true).run g).evs = g.evs ++
      [unlockedDoorEvent t 0, unlockedDoorEvent t 1, fullyUnlockedEvent t] := by
  rw [unlock_event]
  simp [roomUnlockEvents, present, left, right]

theorem fully_unlocking_last (t : Nat) (g : Game) (present : (objAt g t).isNone = false)
    (left : hasD g t leftU = true) (right : hasD g t rightU = false) :
    ((unlockDoors t false true).run g).evs = g.evs ++
      [unlockedDoorEvent t 1, fullyUnlockedEvent t] := by
  rw [unlock_event]
  simp [roomUnlockEvents, present, left, right]

theorem already_fully_unlocked (t : Nat) (g : Game)
    (left : hasD g t leftU = true) (right : hasD g t rightU = true) :
    ((unlockDoors t true true).run g).evs = g.evs := by
  rw [unlock_event]
  cases present : (objAt g t).isNone <;> simp [roomUnlockEvents, present, left, right]

/-- A Room door uses the printed characteristics of the selected split half.
The card data supplies Room membership and each half's printed mana cost. -/
def roomDoor (isRoom : Nat → Bool) (target side : Nat) (g : Game) (player : Nat) :
    Option SB.Perm := do
  let o ← objAt g target
  let designation := if side = 0 then leftU else rightU
  if o.p.ctrl == player && o.lay == Lay.split && isRoom (o.nrm.getD o.p).name &&
      !downNow g target && side < 2 && !o.p.des.contains designation then
    RoomStack.doorAt o side
  else none

/-- 116.2m / 709.5e: unlock a controlled Room door in the loop's paid
special-action window. Each action names the permanent and one half. -/
def roomUnlock (isRoom : Nat → Bool) (cost : Nat → Cost) (target side : Nat) : SAct where
  ok := fun pos g player =>
    (pos.step == .main1 || pos.step == .main2) && seatAllowed g pos.active player &&
      (roomDoor isRoom target side g player).isSome
  se := true
  fee := fun _ g player => (roomDoor isRoom target side g player).map (fun door => cost door.name)
  h := fun _ _ o => if o.p.id = target then
      { o with p := desF (if side = 0 then leftU else rightU) true o.p }
    else o
  hh := by
    intro _ _ o
    by_cases hi : o.p.id = target <;> simp [hi]
  ev := fun player g => roomUnlockEvents target (side == 0) (side != 0) g (some player)

theorem roomUnlock_timing_and_fee (isRoom : Nat → Bool) (cost : Nat → Cost)
    (target side player : Nat) (pos : TurnPos) (c : CS) (door : SB.Perm)
    (hdoor : roomDoor isRoom target side c.ps.s.g player = some door) :
    GameValidAll.specialActionReady (roomUnlock isRoom cost target side) pos c player = true ↔
      seatAllowed c.ps.s.g c.ps.holder player = true ∧
      (pos.step = .main1 ∨ pos.step = .main2) ∧
      seatAllowed c.ps.s.g pos.active player = true ∧ c.ps.s.stack = [] ∧
      (payS c player (cost door.name)).isSome = true := by
  simp [GameValidAll.specialActionReady, roomUnlock, hdoor, and_assoc, beq_iff_eq]

theorem roomUnlock_run (isRoom : Nat → Bool) (cost : Nat → Cost) (target side player : Nat)
    (g : Game) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = target) :
    (∃ updated ∈ ((roomUnlock isRoom cost target side).run player g).objs,
      updated.p.id = target ∧ updated.p.des.contains (if side = 0 then leftU else rightU) = true) ∧
    ((roomUnlock isRoom cost target side).run player g).evs =
      g.evs ++ roomUnlockEvents target (side == 0) (side != 0) g (some player) := by
  refine ⟨?_, rfl⟩
  simp only [SAct.run, List.mem_map]
  refine ⟨_, ⟨o, ho, rfl⟩, ?_⟩
  simp only [roomUnlock, hi, ite_true, desF_id, true_and]
  exact desF_contains _ _ _

theorem roomUnlock_taken (R ctr cpy dest tgt legal X active) (s : FC)
    (isRoom : Nat → Bool) (cost : Nat → Cost) (target side player key : Nat)
    (hr : R.sa key = roomUnlock isRoom cost target side)
    (hd : s.cc.c.ps.stepDone = false)
    (hok : specialActionReady (roomUnlock isRoom cost target side) s.pos s.cc.c player = true) :
    fcstep R ctr cpy dest tgt legal X active s (.sa player key) =
      { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := specialActionApply (roomUnlock isRoom cost target side) s.pos s.cc.c player } } := by
  rw [SpecialLater.sa_step R ctr cpy dest tgt legal X active s player key hd]
  unfold SpecialLater.saRes
  rw [hr, if_pos hok]

end CR.CovW0_K13
