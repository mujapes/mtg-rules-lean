import CR.GraveCastLoop
import CR.PostMoveLoop
import CR.GameValidAllP6
/-!
# 702.146a/b disturb on the loop (R36, GAPS 346 (b))

702.146a and 712.8a/c: the card's front face supplies disturb. The
chosen alternative cost selects the back face before the loop checks
timing, targets and costs. Configure its price and non-exiling
graveyard permission on that back-face name.

702.146b: the same transformed-cast path marks the new spell for
back-face entry. The earlier cast-extension proofs below also apply to
card data that records the entry mark through that hook.
-/
namespace CR.KwDisturbLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop CR.EnterTF

/-- On a disturb cast the ordinary cast pipeline sees the back face,
and a refused cast restores the starting state. -/
theorem cast_back_face (R ctr cpy dest tgt legal X asyncCast) (s : FC)
    (card mode x : Nat) (targets : List Tgt) (alt : Option Nat) (adds divs : List Nat)
    (o : GO) (front : SB.Perm) (ready : s.cc.c.ps.stepDone = false)
    (found : objById s.cc.c.ps.s.g card = some o) (normal : o.nrm = some front)
    (permission : disturbTransformed R s alt o = true) :
    fcstepF R ctr cpy dest tgt legal X asyncCast s (.castC card mode x targets alt adds divs false) =
      faceBack s (fcstep R ctr cpy dest tgt legal X asyncCast (faceIn s card 1 true)
        (.castC card mode x targets alt adds divs false)) := by
  simp [fcstepF, faceStep, ready, found, normal, permission]

#guard
  let front : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.creature, creatureOrBattle := true }
  let back := { front with
    name := 11, ctype := 1 <<< SB.CT.enchantment, creatureOrBattle := false, aura := true, enchK := 1 }
  let card : GO := { zone := .graveyard, p := front, nrm := some front, alt := [back], lay := Lay.tdfc }
  let host : GO := { zone := .battlefield, p := { front with id := 2, name := 12 } }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 1, 0, {}⟩, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true, disturb := fun n => if n == 10 then some 0 else none,
      gyc := fun n => if n == 11 then some (some 0, false) else none,
      alts := fun n => if n == 11 then [⟨{}, 2, 0, {}⟩] else [],
      ntg := fun n _ => if n == 11 then 1 else 0 }
  let step := gstep rules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false
  let start (source : GO) (mana : Nat) : FC :=
    let board : Game :=
      { objs := [source, host], pls := [player, player], fresh := 3
        tbase := fun n => if n == 11 then ⟨back.ctype, false, []⟩ else ⟨front.ctype, true, []⟩ }
    { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := board }, active := 0, holder := 0, passes := 0 }
        pools := [{ c := mana }, {}] } } }
  let proposal := FIn.castC 1 0 0 [.obj 2] (some 0)
  let cast := step (start card 2) proposal
  let g := cast.cc.c.ps.s.g
  let resolved := (step (step cast (.m .pass)) (.m .pass)).cc.c.ps.s.g
  let rejected (s : FC) := s.cc.c.ps.s.g.fresh == 3 && s.cc.c.ps.s.stack.isEmpty &&
    (objById s.cc.c.ps.s.g 1).any (·.p.name == 10) && !marked s.cc.c.ps.s.g 3
  (objById g 3).any (fun o => o.zone == .stack && o.p.name == 11 && o.p.aura) &&
    (cast.cc.c.pools.head?).any (·.c == 0) && marked g 3 &&
    (objById resolved 4).any (fun o => o.zone == .battlefield && o.p.name == 11 && o.p.attached == some 2) &&
    resolved.tback.any (·.1 == 4) &&
    rejected (step (start card 1) proposal) &&
    rejected (step (start card 2) (.castC 1 0 0 [] (some 0))) &&
    rejected (step (start { card with zone := .hand } 2) proposal) &&
    rejected (step (start { card with owner := 1 } 2) proposal)

/-- disturb card data: dist nm = the alternative-cost index of card nm's disturb cost, if it has one -/
def disturbExt (dist : Nat → Option Nat) : Nat → Option Nat → Nat → List (Nat × List Int) :=
  fun nm alt sp => if alt.isSome && alt == dist nm then [(etfTag, [(sp : Int)])] else []

/-- THEOREM (702.146b): a cast that pays the disturb cost marks the new spell (id g.fresh) to enter transformed -/
theorem cast_marks (R : Rules) (dist : Nat → Option Nat) (hR : R.castExt = disturbExt dist)
    (fd : Bool) (nm j : Nat) (g : Game) (sp : Nat) (ad : List Nat) (gx : Option (Nat × Nat × Bool))
    (hd : dist nm = some j) :
    marked (castMark R fd (some j) nm g sp ad gx) g.fresh = true := by
  simp [marked, Ext.get, castMark, cxMark, hR, disturbExt, hd, etfTag]

/-- THEOREM (702.146b, only disturb): a cast for any other cost (its mana cost, or another alternative
cost) writes no row of its own: the extension store is the one the other marks leave -/
theorem other_cost_no_mark (R : Rules) (dist : Nat → Option Nat) (hR : R.castExt = disturbExt dist)
    (fd : Bool) (alt : Option Nat) (nm : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (gx : Option (Nat × Nat × Bool)) (ho : alt = none ∨ alt ≠ dist nm) :
    (castMark R fd alt nm g sp ad gx).ext =
      (adMark ad <| spMark sp (altMark alt (gyMark gx (if fd then fdMark R nm g else g)))).ext := by
  have h0 : disturbExt dist nm alt g.fresh = [] := by
    unfold disturbExt
    rcases ho with h | h
    · simp [h]
    · simp [h]
  funext t; simp [castMark, cxMark, hR, h0]

/-- THEOREM (702.146a): the disturb cost is refused anywhere but the graveyard -/
theorem only_from_graveyard (R : Rules) (g : Game) (pl i nm j : Nat) (hu : gyUse R g pl i = false)
    (hp : R.gyc nm = some (some j, false)) : gyChoiceOK R g pl i nm (some j) = false :=
  gy_alt_only_there R g pl i nm j false hu hp

/-- THEOREM (702.146b + 712.11a on the loop): when the marked spell moves onto the battlefield (its
resolution's zone event, old id = the spell's id), the new permanent is back face up when the move's
triggers are collected -/
theorem enters_back_up (abil fx once pre) (cc : CC) (sp new : Nat) (frm : Zone)
    (hn : pre.evs.length ≤ cc.c.ps.s.g.evs.length)
    (he : Event.zone sp new frm .battlefield ∈ cc.c.ps.s.g.evs.drop pre.evs.length)
    (hk : marked cc.c.ps.s.g sp = true) :
    (new, 1) ∈ (trigC abil fx once pre cc).c.ps.s.g.tback :=
  PostMoveLoop.loop_enters_transformed abil fx once pre cc sp new frm hn he hk

end CR.KwDisturbLoop
