import CR.GraveCastLoop
import CR.PostMoveLoop
/-!
# 702.146a/b disturb on the loop (R36, GAPS 346 (b))

* 702.146a "Disturb [cost]" means "You may cast this card transformed from your graveyard by paying [cost]
  rather than its mana cost." Card data: Rules.gyc nm = some (some j, false) (cast from the graveyard,
  alternative cost j; the graveyard permission machinery of R35, GraveCastLoop).
* 702.146b "A resolving double-faced spell that was cast using its disturb ability enters the battlefield
  with its back face up." Card data (R36): Rules.castExt = disturbExt dist, which marks the spell (id
  g.fresh at the cast) in the EnterTF store (tag 6) exactly when the alternative cost paid is the disturb
  cost; the loop's post-move step then turns the new permanent back face up (PostMoveLoop, 712.11a).
The CR/Disturb module (R?, standalone) stated the same on a toy type; this one is the loop.
-/
namespace CR.KwDisturbLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop CR.EnterTF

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
