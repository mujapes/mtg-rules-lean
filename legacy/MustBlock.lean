import Core2
/-! XMage AttackBlockRestrictionsTest.irresistiblePreyMustBeBlockedTest (509.1c): Llanowar
Elves 1/1 "must be blocked if able", Alpha Myr 2/1 also attacks; the defender tries to block
the Myr with Bronze Sable 2/1. That declaration obeys 0 requirements while Sable-on-Elves obeys
1, so the legal declaration is Sable on Elves: both die, the Myr connects, B 18. -/
def elves : Obj := { id := 1, zone := .battlefield, creature := true, power := 1, toughness := 1 }
def myr : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 1 }
def sable : Obj := { id := 3, zone := .battlefield, creature := true, power := 2, toughness := 1, controller := 2 }
def gPrey : Game := { objs := [elves, myr, sable], life := 20 }

theorem irresistible_prey :
    mustBeBlockedScore 1 [(3, 2)] < mustBeBlockedScore 1 (bestDecl gPrey 1 [3]) ∧
    bestDecl gPrey 1 [3] = [(3, 1)] ∧
    (let g := combatK gPrey [1, 2] (bestDecl gPrey 1 [3])
     g.objs.map (·.zone) = [.graveyard, .battlefield, .graveyard] ∧ g.life2 = 18) := by decide

/-! test_MustBlocking_full_blockers_human: Bloodscent ("all creatures able to block target
creature do so") on Sonorous Howlbonder 2/2 menace + "can't be blocked except by three or
more"; three Memnites 1/1. Each blocking creature obeys one requirement, so the best legal
declaration (restrictions via legalBlocksN) is all three: Howlbonder dies, B 20. -/
def lureScore (d : List (Nat × Nat)) : Nat := d.length
def bestLure (g : Game) (a : Nat) (bs : List Nat) : List (Nat × Nat) :=
  ((declsFor a bs).filter fun d => legalBlocksN g d == d).foldl
    (fun acc d => if lureScore d > lureScore acc then d else acc) []
def howl : Obj := { id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, menace := true, minBlockers := 3 }
def mem (i : Nat) : Obj := { id := i, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }
def gHowl : Game := { objs := [howl, mem 2, mem 3, mem 4], life := 20 }

theorem bloodscent_full :
    (bestLure gHowl 1 [2, 3, 4]).length = 3 ∧
    (bestLure { gHowl with objs := [howl, mem 2, mem 3] } 1 [2, 3]) = [] ∧
    (let g := combatK gHowl [1] (bestLure gHowl 1 [2, 3, 4])
     (find g 1).map (·.zone) = some .graveyard ∧ g.life2 = 20) := by decide
