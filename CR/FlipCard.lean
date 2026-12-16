import CR.CovW1b_K14

/-!
# 710 flip cards
* 710.1b/710.2 alternative name/text/type/P-T only on the battlefield AND flipped
* 710.1c color and mana cost never change by flipping
* 710.4 one-way: no unflip; leaving the battlefield forgets it (new object, 400.7)
-/
namespace CR.Flip

structure Side where
  name : Nat
  text : Nat
  pt : Int × Int

structure P where
  onBf : Bool
  flipped : Bool
  cost : Nat
  color : Nat

def flip (p : P) : P := if p.onBf then { p with flipped := true } else p
def leave (p : P) : P := { p with onBf := false, flipped := false }
def side (top bot : Side) (p : P) : Side := if p.onBf && p.flipped then bot else top

theorem flip_idem (p : P) : flip (flip p) = flip p := by unfold flip; split <;> simp_all
theorem flip_keeps_cost_color (p : P) : (flip p).cost = p.cost ∧ (flip p).color = p.color := by
  unfold flip; split <;> simp
theorem off_bf_normal (t b : Side) (p : P) (h : p.onBf = false) : side t b p = t := by simp [side, h]
theorem leave_forgets (p : P) : (leave p).flipped = false := rfl
theorem flipped_alt (t b : Side) (p : P) (h : p.onBf = true) : side t b (flip p) = b := by simp [flip, side, h]
end CR.Flip

namespace CR.Flip
open CR.Gm CR.GameValid

def flippedStatus : SB.Desig := .other 7104

def isFlipped (o : GO) : Bool := o.p.des.contains flippedStatus

private def flipFace (o : GO) : Option SB.Perm :=
  if o.lay == Lay.flip then o.alt[0]? else none

private def flipProfile (o : GO) (face : Option SB.Perm) : SB.Perm :=
  let profile := (face.map (fun p => wear p o.p)).getD o.p
  desF flippedStatus true { profile with color := o.p.color }

private def flipObject (id : Nat) (g : Game) (o : GO) : GO :=
  if (findBf g id).any (fun permanent => !isFlipped permanent) then
    if o.p.id == id && onBf o then
      let top := (CovW1b_K14.mergeTopComponent g id).getD o
      { o with p := flipProfile o (flipFace top) }
    else if o.partOf == some id && o.lay == Lay.flip then
      { o with p := flipProfile o (flipFace o) }
    else o
  else o

private theorem flipObject_kept (id : Nat) (g : Game) : Kept (flipObject id g) := by
  intro o
  unfold flipObject
  split
  · split
    · cases selected : flipFace ((CovW1b_K14.mergeTopComponent g id).getD o) <;> simp [selected, flipProfile, wear]
    · split
      · cases selected : flipFace o <;> simp [selected, flipProfile, wear]
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 701.22 / 710: flipping changes the existing permanent in place.
When the permanent is merged, flip-card components use their alternate face. -/
def flipPermanent (id : Nat) : EffI :=
  .gen (flipObject id) (fun g => g) (flipObject_kept id)
    (fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩)

theorem flip_already_flipped (g : Game) (id : Nat) (o : GO)
    (found : findBf g id = some o) (flipped : isFlipped o = true) :
    (flipPermanent id).run g = g := by
  have noChange : flipObject id g = (fun o => o) := by
    funext o
    simp [flipObject, found, flipped]
  simp [flipPermanent, EffI.run, genRun, noChange, List.map_id_fun]

theorem flip_permanent_same_objects (g : Game) (id : Nat) :
    ((flipPermanent id).run g).objs.map (fun o => (o.p.id, o.zone)) =
      g.objs.map (fun o => (o.p.id, o.zone)) :=
  genRun_idz (flipObject id) (fun g => g) (flipObject_kept id) g

theorem new_incarnation_unflipped (o : GO) :
    isFlipped { o with p := o.p.reborn } = false := by
  simp [isFlipped, SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]

private def flipExample : GO :=
  let face : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1, color := 4 }
  { zone := .battlefield, token := false, p := face, lay := Lay.flip,
    nrm := some face, alt := [{ face with name := 2, tough := 6, color := 1 }] }

example :
    let g : Game := { objs := [flipExample], pls := [] }
    let result := (flipPermanent 1).run g
    (findBf result 1).map (fun o => (o.p.name, o.p.tough, o.p.color, isFlipped o)) =
      some (2, 6, 4, true) := by decide

example :
    let host := { flipExample with lay := 0, nrm := none, alt := [] }
    let component := { flipExample with zone := .phased, p := { flipExample.p with id := 2 } }
    let g : Game := { objs := [host, component], pls := [], fresh := 3 }
    let merged := (CovW1b_K14.mergeStep 1 2 true).run g
    let result := (flipPermanent 1).run merged
    ((findBf result 1).map (fun o => (o.p.name, o.p.tough, o.p.color)),
      (objById result 2).map (fun o => (o.p.name, o.zone))) =
      (some (2, 6, 4), some (2, .phased)) := by decide

end CR.Flip
