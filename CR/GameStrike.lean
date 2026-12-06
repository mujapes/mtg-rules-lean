import CR.GameDamage
import CR.Strike
/-!
# First and double strike in the flow (510.4, 702.4, 702.7) — joins Strike.strikeSteps

* 510.4 if any attacker/blocker has first or double strike as the damage step begins, only
        those deal damage; then players get priority; then a SECOND combat damage step with
        the creatures that had neither at the first step's start plus those that now have
        double strike (Strike.lean proves at most two steps and no double hit without double strike)
* keyword snapshot k0 taken when the first step begins; k1 read when the second begins
* amounts are checked (Combat.legal) only for attackers dealing damage in this step
-/
namespace CR.Gm
open CR

structure FX where
  fd : FD
  stage : Nat := 0                 -- 0: nothing dealt, 1: first-strike step dealt, 2: done
  snapFS : List Nat := []          -- had first strike at step-1 start
  snapDS : List Nat := []          -- had double strike at step-1 start

/-- 510.4/702.7/702.4: first/double strike as layer 6 gives them NOW (kw6: grants, loses-all) -/
def kwNow (g : Game) (c : Nat) : KW :=
  match g.objs.find? (fun o => o.p.id == c && onBf o) with
  | some o => ⟨(kw6 g o).testBit SB.Flag.firstStrike, (kw6 g o).testBit SB.Flag.doubleStrike⟩
  | none => ⟨false, false⟩

def kwSnap (x : FX) (c : Nat) : KW := ⟨x.snapFS.contains c, x.snapDS.contains c⟩

def alive (g : Game) (c : Nat) : Bool := (permOf g c).isSome

def gOf (x : FX) : Game := x.fd.fb.fa.fs.ps.s.g

/-- this step's damage dealers (510.4 via Strike.strikeSteps) -/
def stepDealers (x : FX) : List Nat :=
  let g := gOf x
  let cs := dealers x.fd.fb
  if x.stage = 0 then (strikeSteps cs (kwNow g) (kwNow g) (alive g)).headD []
  else (strikeSteps cs (kwSnap x) (kwNow g) (alive g)).getD 1 []

def amountsIn (g : Game) (fb : FB) (ds : List Nat) (asg : List (Nat × Tgt × Nat)) : Bool :=
  fb.fa.attackers.all fun a => !ds.contains a || CR.legal (atkOf g a) (blkList g fb a) (!(blockersFor fb a).isEmpty) (assignOf g fb asg a)

def canDealX (x : FX) : Bool :=
  x.fd.fb.fa.fs.pos.step == .damage && x.fd.fb.fa.fs.ps.passes == 0 && x.fd.fb.fa.fs.ps.s.stack.isEmpty && x.stage < 2

/-- one damage step of the strike flow, with the damage-dealing function `dstep` as a parameter
(plain damageStep here; DmgResult.dealXR plugs in the full 120.3 results) -/
def dealXG (dstep : Game → List Nat → List (Nat × Tgt × Nat) → Game) (dp : Nat) (x : FX) (asg : List (Nat × Tgt × Nat)) : FX :=
  if canDealX x && asg.all (entryOK x.fd.fb dp) && amountsIn (gOf x) x.fd.fb (stepDealers x) asg then
    { fd := { setG x.fd (dstep (gOf x) (stepDealers x) asg) with dealt := true },
      stage := if x.stage = 0 && (strikeSteps (dealers x.fd.fb) (kwNow (gOf x)) (kwNow (gOf x)) (alive (gOf x))).length == 2 then 1 else 2,
      snapFS := if x.stage = 0 then (dealers x.fd.fb).filter (fun c => (kwNow (gOf x) c).fs) else x.snapFS,
      snapDS := if x.stage = 0 then (dealers x.fd.fb).filter (fun c => (kwNow (gOf x) c).ds) else x.snapDS }
  else x

def dealX (dp : Nat) (x : FX) (asg : List (Nat × Tgt × Nat)) : FX := dealXG damageStep dp x asg

/-- any damage function: at most two damage steps -/
theorem no_third_stepG (dstep dp) (x : FX) (asg) (h : x.stage = 2) : dealXG dstep dp x asg = x := by
  unfold dealXG; rw [if_neg]; simp [canDealX, h]

/-- 510.4: after the first-strike step, the damage step does not end: players get priority
again with the active player first, and the second damage step follows -/
def secondStep (x : FX) : FX :=
  { x with fd := { x.fd with fb := { x.fd.fb with fa := { x.fd.fb.fa with fs := { x.fd.fb.fa.fs with
      ps := { x.fd.fb.fa.fs.ps with holder := x.fd.fb.fa.fs.pos.active, passes := 0, stepDone := false } } } } } }

def moveX (t : Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (x : FX) (d : Option (Nat × Nat)) : FX :=
  if x.fd.fb.fa.fs.ps.stepDone && x.fd.fb.fa.fs.pos.step == .damage && x.stage == 1 then secondStep x
  else { x with fd := { x.fd with fb := { x.fd.fb with fa := moveA t abil eff x.fd.fb.fa d } } }

/-- damage is dealt in at most two steps: after the second (or the only) one, nothing more -/
theorem no_third_step (dp) (x : FX) (asg) (h : x.stage = 2) : dealX dp x asg = x := by
  exact no_third_stepG _ dp x asg h

/-- 510.4: with a first-strike step pending, the game stays in the combat damage step -/
theorem stays_for_second (t abil eff) (x : FX) (d) (hd : x.fd.fb.fa.fs.ps.stepDone = true)
    (hs : x.fd.fb.fa.fs.pos.step = .damage) (h1 : x.stage = 1) :
    (moveX t abil eff x d).fd.fb.fa.fs.pos = x.fd.fb.fa.fs.pos ∧
    (moveX t abil eff x d).fd.fb.fa.fs.ps.holder = x.fd.fb.fa.fs.pos.active := by
  simp [moveX, hd, hs, h1, secondStep]

/-- every damage step only moves no objects (deaths come from the SBA check between steps) -/
theorem dealX_keeps_ids (dp) (x : FX) (asg) :
    (gOf (dealX dp x asg)).objs.map (fun o => (o.p.id, o.zone)) = (gOf x).objs.map (fun o => (o.p.id, o.zone)) := by
  unfold dealX dealXG; split
  · exact damage_step_keeps_ids _ _ _
  · rfl

end CR.Gm
