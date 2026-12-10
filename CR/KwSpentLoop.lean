import CR.KwCondAlt
import CR.GameValidAllP5
/-!
# The amount of mana spent on a spell, recorded by the loop; 702.191 increment (R30, GAPS 340 (1))

R30 hub: castC writes `Game.spent` (spell id, `costSpent` of the cost it pays: colored, generic and
{S} symbols) through `fdIn`/`castMark`/`spMark` when the cast goes through, next to the face-down
mark and the alternative cost (KwAltPaid).
* spent_mark / spent_other: the record holds exactly the amount for the new id, older ones stay
* spent_is_paid (601.2h): the recorded amount is exactly what the pool loses when the cost is paid
  (Casting.pay_conserves)
* incrLoop / incr_loop_iff (702.191a): increment's condition read from the record of the spell
  just cast ("if the amount of mana you spent is greater than this creature's power or toughness")
-/
namespace CR.KwSpentLoop
open CR CR.Gm CR.GameValid CR.GameValidAll

def spentOf (g : Game) (id : Nat) : Nat := (g.spent.lookup id).getD 0

/-- THEOREM (601.2h): the mark records the amount for the id the spell is about to get -/
theorem spent_mark (g : Game) (sp : Nat) : spentOf (spMark sp g) g.fresh = sp := by
  simp [spentOf, spMark, List.lookup]

theorem spent_other (g : Game) (sp id : Nat) (h : id ≠ g.fresh) : spentOf (spMark sp g) id = spentOf g id := by
  simp only [spentOf, spMark, List.lookup]
  have : (id == g.fresh) = false := by simp [h]
  rw [this]

/-- THEOREM (601.2h): what is recorded is exactly what the payment takes from the pool -/
theorem spent_is_paid (pool p' : Mana) (k : Cost) (h : pay pool k = some p') :
    p'.total + costSpent k = pool.total := by
  have := pay_conserves pool k p' h
  unfold costSpent; omega

/-- 702.191a: increment's condition for the spell with id sid, read from the loop's record -/
def incrLoop (g : Game) (sid : Nat) (isCre : Bool) (pow tough : Nat) : Bool :=
  KwCondAlt.incrOK isCre (spentOf g sid) pow tough

/-- THEOREM (702.191a): the condition holds exactly when the recorded amount exceeds the power or
the toughness of the creature with increment -/
theorem incr_loop_iff (g : Game) (sid pow tough : Nat) :
    incrLoop g sid true pow tough = true ↔ pow < spentOf g sid ∨ tough < spentOf g sid := by
  simp [incrLoop, KwCondAlt.incrOK]

end CR.KwSpentLoop
