import CR.KwAddPaid
import CR.PopulateLoop
/-!
# 702.157 squad and 702.175 offspring on the loop (R30)

Both are additional costs (601.2b) whose effect comes from an ETB trigger of the permanent the spell
becomes: "When this creature enters, if its squad cost was paid, create a token that's a copy of it
for each time its squad cost was paid" (702.157a) and "When this permanent enters, if its offspring
cost was paid, create a token that's a copy of it, except it's 1/1" (702.175a). R30 made both
readable on the loop: the costs paid are remembered per spell (Game.addp, KwAddPaid: the permanent
finds its spell through the zone event, 400.7) and EffI.tokenOf creates a token from a profile read
at resolution (PopulateLoop).
* selfCopy: the copiable values of the permanent as it is now (707.2, SB.Perm.reborn)
* squadE / squad_zero / squad_fresh: one copy per time paid (paidTimes), none if unpaid; each
  copy is a new object (the object counter advances once per token)
* offE / off_unpaid / off_paid / off_one_one: one 1/1 copy iff the offspring cost was paid
* 603.4: the "if ... was paid" condition is read as the trigger resolves (the effect reads the game)
-/
namespace CR.KwSquadOffspring
open CR CR.Gm CR.GameValid CR.KwAddPaid

/-- 707.2: the token copy's profile: the permanent's copiable values as a new object -/
def selfCopy (n : Nat) (g : Game) : Option SB.Perm :=
  (g.objs.find? (fun o => o.p.id == n && onBf o)).map (fun o => o.p.reborn)

/-- n tokenOf instructions in sequence -/
def repeatE (e : EffI) : Nat → EffI
  | 0 => .prims 0 []
  | k + 1 => .seq e (repeatE e k)

/-- 702.157a: squad cost index j on permanent n -/
def squadE (n j : Nat) : EffI := .look (fun g => paidTimes g n j) (repeatE (.tokenOf (selfCopy n)))

/-- 702.175a: offspring cost index j on permanent n: the copy is 1/1 -/
def offE (n j : Nat) : EffI :=
  .look (fun g => if permPaid g n j then 1 else 0) (fun b => if b = 1 then .tokenOf (fun g => (selfCopy n g).map (fun p => { p with power := 1, tough := 1 })) else .prims 0 [])

theorem repeat_zero_run (e : EffI) (g : Game) : (repeatE e 0).run g = g := by
  simp [repeatE, EffI.run, runPrims]

/-- THEOREM (702.157a): squad cost never paid: no token -/
theorem squad_zero (n j : Nat) (g : Game) (h : paidTimes g n j = 0) : (squadE n j).run g = g := by
  simp [squadE, EffI.run, h, repeat_zero_run]

/-- each tokenOf copy of a permanent that is there advances the object counter by one -/
theorem tokenOf_fresh (n : Nat) (g : Game) (p : SB.Perm) (h : selfCopy n g = some p) :
    ((EffI.tokenOf (selfCopy n)).run g).fresh = g.fresh + 1 := by
  simp [EffI.run, h, create]

/-- THEOREM (702.157a, 111.1): one paid time with the permanent there: exactly one new token -/
theorem squad_one (n j : Nat) (g : Game) (p : SB.Perm) (h1 : paidTimes g n j = 1) (hc : selfCopy n g = some p) :
    ((squadE n j).run g).fresh = g.fresh + 1 := by
  simp [squadE, EffI.run, h1, repeatE, hc, create, runPrims]

/-- THEOREM (702.175a): offspring cost not paid: nothing -/
theorem off_unpaid (n j : Nat) (g : Game) (h : permPaid g n j = false) : (offE n j).run g = g := by
  simp [offE, EffI.run, h, runPrims]

/-- THEOREM (702.175a): offspring cost paid and the permanent there: exactly one token, a 1/1 copy -/
theorem off_paid (n j : Nat) (g : Game) (p : SB.Perm) (h : permPaid g n j = true) (hc : selfCopy n g = some p) :
    (offE n j).run g = create g { p with power := 1, tough := 1 } := by
  simp [offE, EffI.run, h, hc]

end CR.KwSquadOffspring
