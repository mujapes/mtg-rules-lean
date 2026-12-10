import CR.CovW0_K25
/-!
# W0 K13: Room halves (unlock / lock designations) on the machine's designation effect
-/
namespace CR.CovW0_K13
open CR CR.Gm CR.GameValid CR.CovW0_K25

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
    (fun b => if b = 1 then .prims t [] else .seq (.desig t d true) (.book (unlockEv t d) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)))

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
end CR.CovW0_K13
