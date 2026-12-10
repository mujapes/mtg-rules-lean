import CR.KwAddPaid
/-!
# 702.166 Bargain on the loop (R31): "bargained" read from the additional costs paid

702.166a bargain is an optional additional cost (601.2b); the loop's castC records the additional
costs chosen for each spell in Game.addp when the cast goes through (R30 hub, KwAddPaid). With the
card data giving the index `j` of the bargain cost among the card's additional costs:
* bargained: 702.166b the spell has been bargained = j is among its recorded additional costs
* bargained_mark: castC's record makes the new spell bargained exactly when j was chosen
* bargained_other: the record of a new cast does not change any other spell's bargained status
* permBargained: 702.166c the linked "if it was bargained" ability of the PERMANENT it became reads
  the same record through the stack -> battlefield zone event (400.7)
Still open (GAPS 336/334 family): the sacrifice part of the cost (Cost is mana only) and 702.166d
(targets chosen only if bargained: choiceOK does not see the additional costs).
-/
namespace CR.KwBargain
open CR CR.Gm CR.GameValid CR.GameValidAll CR.KwAddPaid

/-- 702.166b: spell id has been bargained (j = the bargain cost's index, card data) -/
def bargained (g : Game) (id j : Nat) : Bool := (addPaid g id).contains j

/-- THEOREM (702.166b, 601.2b): the cast's record makes the new spell bargained iff j was chosen -/
theorem bargained_mark (g : Game) (ad : List Nat) (j : Nat) :
    bargained (adMark ad g) g.fresh j = ad.contains j := by
  simp [bargained, add_mark]

/-- THEOREM: other spells keep their status -/
theorem bargained_other (g : Game) (ad : List Nat) (id j : Nat) (h : id ≠ g.fresh) :
    bargained (adMark ad g) id j = bargained g id j := by
  simp [bargained, add_other g ad id h]

/-- 702.166c: the permanent's linked ability "if it was bargained" -/
def permBargained (g : Game) (n j : Nat) : Bool := permPaid g n j

theorem permBargained_iff (g : Game) (n j t : Nat) (h : spellOfPerm g n = some t) :
    permBargained g n j = bargained g t j := permPaid_iff g n j t h

/-- a permanent that did not come from a spell was not bargained -/
theorem permBargained_none (g : Game) (n j : Nat) (h : spellOfPerm g n = none) : permBargained g n j = false :=
  (permPaid_none g n j h).1

end CR.KwBargain
