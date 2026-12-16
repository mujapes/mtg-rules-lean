import CR.KwAltPaid
import CR.GraveCastLoop
/-!
# 702.138a/b/d escape on the loop (R35, after the graveyard-casting core pass)

* 702.138a "Escape [cost]" means "You may cast this card from your graveyard by paying [cost] rather than
  paying its mana cost": card data Rules.gyc nm = some (some j, false) (alternative cost j, not exiled).
* 702.138b "A spell or permanent 'escaped' if that spell ... was cast from a graveyard with an escape
  ability": on the loop, the spell's alternative-cost record Game.altp (spell id, j). Since the loop
  refuses the escape cost anywhere but the graveyard (GraveCastLoop.gy_alt_only_there), "the record
  says j" is exactly "cast from the graveyard with escape".
* 702.138d "escapes with [ability]" = "if this escaped, it has [ability]": card data reads `escaped`
  (an effect reads it through KwAltPaid.altIf on the spell id).
-/
namespace CR.KwEscapeLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop CR.KwAltPaid

/-- 702.138b: the spell with id sp of card nm escaped -/
def escaped (R : Rules) (g : Game) (sp nm : Nat) : Bool :=
  match R.gyc nm with
  | some (some j, false) => altPaid g sp == some j
  | _ => false

/-- THEOREM (702.138b): a cast for the escape cost records the new spell (id g.fresh) as escaped -/
theorem cast_escaped (R : Rules) (fd : Bool) (nm j : Nat) (g : Game) (sp : Nat) (ad : List Nat)
    (gx : Option (Nat × Nat × Bool)) (hp : R.gyc nm = some (some j, false)) :
    escaped R (castMark R fd (some j) nm g sp ad gx) g.fresh nm = true := by
  have h0 : (if fd then fdMark R nm g else g).fresh = g.fresh := by
    split
    · exact (fdMark_objs R nm g).2
    · rfl
  have h1 : (gyMark gx (if fd then fdMark R nm g else g)).fresh = g.fresh := (gyMark_objs _ _).2.trans h0
  unfold escaped; rw [hp]
  simp only [castMark, cxMark, adMark, spMark, altMark, altPaid, h1, List.lookup, beq_self_eq_true]

/-- THEOREM (702.138a/b): from anywhere but the graveyard the escape cost is refused, so a spell cast
from the hand is never recorded as escaped by its castC -/
theorem not_from_hand (R : Rules) (g : Game) (pl i nm j : Nat) (hu : gyUse R g pl i = false)
    (hp : R.gyc nm = some (some j, false)) : gyChoiceOK R g pl i nm (some j) = false :=
  gy_alt_only_there R g pl i nm j false hu hp

/-- THEOREM (702.138a): from the graveyard an escape card must be cast for the escape cost -/
theorem from_gy_escape_cost (R : Rules) (g : Game) (pl i nm j : Nat) (alt : Option Nat) (hu : gyUse R g pl i = true)
    (hp : R.gyc nm = some (some j, false)) (noMayhem : mayhemPermission R g pl i nm = none) (noExtra : extraGraveCastAt g pl i alt = none)
    (automatic : extraGraveCastChoice g pl i = none) :
    gyChoiceOK R g pl i nm alt = true ↔ alt = some j :=
  gy_alt R g pl i nm alt j false hu hp noMayhem noExtra automatic

/-- THEOREM (702.138d): "escapes with [effect]": the escaped spell's effect is the escape version -/
theorem escapes_with (sp j : Nat) (e1 e0 : EffI) (g : Game) (h : altPaid g sp = some j) :
    (altIf sp j e1 e0).run g = e1.run g := altIf_paid sp j e1 e0 g h

end CR.KwEscapeLoop
