import CR.GameValidAllP5
/-!
# Additional costs paid, remembered past resolution (R30, GAPS 337 (3))

R30 hub: castC records the additional costs paid for each spell in `Game.addp` (spell id, chosen
indices) through `fdIn`/`castMark`/`adMark`, when the cast goes through. A permanent spell that
resolves becomes a new object (400.7) and the move is logged as the zone event stack -> battlefield
(old id, new id), so the permanent's own abilities can ask "if its [additional] cost was paid"
(702.33d kicker on a permanent, 702.174b gift, 702.175a offspring, 702.157a squad: how many times).
* add_mark / add_other: the record holds exactly the chosen list for the new id, older ones stay
* spellOfPerm: the spell a permanent came from (the zone event's old id)
* spellOf_resolve: when a spell resolves onto the battlefield, its new object finds it
* permPaid / permPaid_iff / paidTimes: the condition and the count, read through the link
-/
namespace CR.KwAddPaid
open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

def addPaid (g : Game) (id : Nat) : List Nat := (g.addp.lookup id).getD []

/-- THEOREM (601.2b): the mark records the chosen additional costs for the id the spell is about to get -/
theorem add_mark (g : Game) (ad : List Nat) : addPaid (adMark ad g) g.fresh = ad := by
  simp [addPaid, adMark, List.lookup]

theorem add_other (g : Game) (ad : List Nat) (id : Nat) (h : id ≠ g.fresh) :
    addPaid (adMark ad g) id = addPaid g id := by
  simp only [addPaid, adMark, List.lookup]
  have : (id == g.fresh) = false := by simp [h]
  rw [this]

/-- 400.7: the spell object a permanent came from (the first stack -> battlefield zone event naming it) -/
def spellOfPerm (g : Game) (n : Nat) : Option Nat :=
  g.evs.findSome? fun e => match e with
    | .zone t n' .stack .battlefield => if n' == n then some t else none
    | _ => none

/-- THEOREM (400.7, 608.3): a spell that resolves onto the battlefield is found by its new object -/
theorem spellOf_resolve (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hn : spellOfPerm g g.fresh = none) :
    spellOfPerm (moveStackObj g t .battlefield) g.fresh = some t := by
  unfold spellOfPerm at hn ⊢
  unfold moveStackObj; rw [hf]
  simp only [StickerClock.renewSelected_evs, List.findSome?_append, hn, Option.none_or]
  simp [stackMoveEvents, List.findSome?]

/-- "if its additional cost j was paid", for the permanent n -/
def permPaid (g : Game) (n j : Nat) : Bool :=
  match spellOfPerm g n with
  | some t => (addPaid g t).contains j
  | none => false

theorem permPaid_iff (g : Game) (n j t : Nat) (h : spellOfPerm g n = some t) :
    permPaid g n j = (addPaid g t).contains j := by
  simp [permPaid, h]

/-- 702.157a squad: how many times cost j was paid (card data lists the squad cost once per payable time) -/
def paidTimes (g : Game) (n j : Nat) : Nat :=
  match spellOfPerm g n with
  | some t => (addPaid g t).count j
  | none => 0

/-- a permanent that did not come from a spell (no link) paid nothing -/
theorem permPaid_none (g : Game) (n j : Nat) (h : spellOfPerm g n = none) : permPaid g n j = false ∧ paidTimes g n j = 0 := by
  simp [permPaid, paidTimes, h]

end CR.KwAddPaid
