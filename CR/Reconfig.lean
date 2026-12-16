import CR.GameValidP3

/-!
# 702.151 reconfigure (+ 702.92 living weapon)
* reconfigure attach: to ANOTHER target creature you control (sorcery speed); while attached it
  isn't a creature (151b); unattach: only if attached
* living weapon: when it enters, create a 0/0 black Phyrexian Germ token and attach this to it
-/
namespace CR.Rec

structure E where
  self : Nat
  attached : Option Nat := none

def isCreature (e : E) : Bool := e.attached.isNone

def attach (e : E) (t : Nat) (yours : List Nat) : E :=
  if t != e.self && yours.contains t then { e with attached := some t } else e
def unattach (e : E) : E := { e with attached := none }

theorem attached_not_creature (e : E) (t : Nat) (y : List Nat) (h1 : t ≠ e.self) (h2 : y.contains t = true) :
    isCreature (attach e t y) = false := by
  have : t ∈ y := by simpa using h2
  simp [attach, isCreature, h1, this]
theorem not_to_self (e : E) (y : List Nat) : attach e e.self y = e := by simp [attach]
theorem unattach_creature (e : E) : isCreature (unattach e) = true := rfl
open CR.Gm CR.GameValid

/-- The attach mode targets another creature controlled by the source's
controller. Its resolution still goes through ordinary attachment legality. -/
def reconfigureTarget (g : Game) (source target : Nat) : Bool :=
  source != target && (findBf g source).any (fun equipment =>
    (findBf g target).any (fun creature =>
      ctlLive g equipment == ctlLive g creature && (UNow.tyU g.tbase g creature).cre))

def reconfigureAttachAbility (cost : Cost) : Ab := { mana := cost, sorc := true }

def reconfigureAttach (source target : Nat) : EffI :=
  .look (fun g => if reconfigureTarget g source target then 1 else 0) fun legal =>
    if legal = 1 then .attach source target else .prims source []

def reconfigureDetachAllowed (g : Game) (source : Nat) : Bool :=
  (findBf g source).any fun equipment =>
    (equipment.p.attached.bind (findBf g)).any (fun creature => (UNow.tyU g.tbase g creature).cre)

/-- Use the activation cost guard to enforce the condition before payment
and the activation's sorcery-speed restriction in the ordinary loop. -/
def reconfigureDetachAbility (cost : Cost) : Ab :=
  { mana := cost, sorc := true,
    xc := some { ok := fun g _ source _ => reconfigureDetachAllowed g source } }

private def reconfigureDetachObject (source : Nat) (_ : Game) (o : GO) : GO :=
  if o.p.id == source && onBf o && o.p.attached.isSome then
    { o with p := { o.p with
        attached := none, attachedPl := none
        creatureOrBattle := o.p.creatureOrBattle || o.p.reconf } }
  else o

private def reconfigureDetachLog (source : Nat) (g : Game) : Game :=
  match (findBf g source).bind (·.p.attached) with
  | none => g
  | some host => { g with evs := g.evs ++ [.unattached source host] }

/-- 702.151a–b, 701.3d: unattach the current incarnation, restore its
creature status, and record the ordinary unattaching event. -/
def reconfigureDetach (source : Nat) : EffI :=
  .gen (reconfigureDetachObject source) (reconfigureDetachLog source)
    (fun _ o => by unfold reconfigureDetachObject; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun g => by unfold reconfigureDetachLog; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem detach_creature_status (source : Nat) (g : Game) (o : GO)
    (identity : o.p.id = source) (onField : onBf o = true)
    (equipped : o.p.attached.isSome = true) (reconfigure : o.p.reconf = true) :
    (reconfigureDetachObject source g o).p.creatureOrBattle = true ∧
      (reconfigureDetachObject source g o).p.attached = none := by
  simp [reconfigureDetachObject, identity, onField, equipped, reconfigure]

private def reconfigureExample : Game :=
  let face : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1 }
  { objs := [{ zone := .battlefield, p := { face with reconf := true, attached := some 2 } },
      { zone := .battlefield, p := { face with id := 2, creatureOrBattle := true } }]
    pls := [], fresh := 3 }

example :
    let g := (reconfigureDetach 1).run reconfigureExample
    ((findBf g 1).map (fun o => (o.p.isCreature, o.p.attached)), g.evs) =
      (some (true, none), [.unattached 1 2]) := by decide

end CR.Rec
