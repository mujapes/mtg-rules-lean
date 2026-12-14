import CR.CovW0_K25
import CR.SpecialLater
/-!
# W0 K13: Room halves (unlock / lock designations) on the machine's designation effect
-/
namespace CR.CovW0_K13
open CR CR.Gm CR.GameValid CR.GameValidAll CR.CovW0_K25

/-- 709.5c: the unlocked designations (printed-designation codes) -/
def leftU : SB.Desig := .other 7091
def rightU : SB.Desig := .other 7092

def hasD (g : Game) (t : Nat) (d : SB.Desig) : Bool := (objAt g t).any (·.p.des.contains d)

/-- the unlock event (709.5h), tag 7095: [permanent, which half] -/
def unlockEv (t : Nat) (d : SB.Desig) : Game → Game := fun g => Ext.emit g 7095 [t, if d = leftU then 0 else 1]

/-- 709.5f: unlock half d of t: only a locked half can be chosen; it gets the designation and the
unlock is logged -/
def unlockE (t : Nat) (d : SB.Desig) : EffI :=
  .look (fun g => if hasD g t d then 1 else 0)
    (fun b => if b = 1 then .prims t [] else .seq (.desig t d true) (.book (unlockEv t d) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)))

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

/-- THEOREM (709.5f): unlocking a locked half of a permanent gives it that unlocked designation -/
theorem unlock_gives (t : Nat) (d : SB.Desig) (g : Game) (hp : (objAt g t).isSome) (hl : hasD g t d = false) :
    hasD ((unlockE t d).run g) t d = true := by
  simp only [unlockE, EffI.run, hl, Bool.false_eq_true, ite_false]
  rw [if_neg (by decide : ¬ (0:Nat) = 1)]
  simp only [EffI.run]
  have := hasD_desig g t d true hp
  exact this

/-- THEOREM (709.5g): locking a half removes its unlocked designation -/
theorem lock_removes (t : Nat) (d : SB.Desig) (g : Game) (hp : (objAt g t).isSome) :
    hasD ((lockE t d).run g) t d = false := hasD_desig g t d false hp

/-- THEOREM (709.5h): "whenever you unlock" sees exactly the unlocks that gave the designation: a
locked half logs one unlock event, an already unlocked half changes nothing and logs none -/
theorem unlock_event (t : Nat) (d : SB.Desig) (g : Game) :
    (hasD g t d = false → ((unlockE t d).run g).evs = ((EffI.desig t d true).run g).evs ++ [.ext 7095 [t, if d = leftU then 0 else 1]]) ∧
    (hasD g t d = true → (unlockE t d).run g = g) := by
  constructor
  · intro hl
    simp only [unlockE, EffI.run, hl, Bool.false_eq_true, ite_false]
    rw [if_neg (by decide : ¬ (0:Nat) = 1)]; rfl
  · intro hl; simp [unlockE, EffI.run, hl, runPrims]

/-- A Room door uses the printed characteristics of the selected split half.
The card data supplies Room membership and each half's printed mana cost. -/
def roomDoor (isRoom : Nat → Bool) (target side : Nat) (g : Game) (player : Nat) :
    Option SB.Perm := do
  let o ← objAt g target
  let designation := if side = 0 then leftU else rightU
  if o.p.ctrl == player && o.lay == Lay.split && isRoom (o.nrm.getD o.p).name &&
      !downNow g target && side < 2 && !o.p.des.contains designation then
    o.alt[side]?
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
  ev := fun _ _ => [.ext 7095 [target, if side = 0 then 0 else 1]]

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
      g.evs ++ [.ext 7095 [target, if side = 0 then 0 else 1]] := by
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
