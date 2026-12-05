import Core
/-! XMage AttackBlockRestrictionsTest.testChampionOfLambholt: "creatures with power less than
Champion of Lambholt's power can't block creatures you control". Champion is 2/2 (one +1/+1
counter from Baneslayer entering). Angelic Wall 0/4 and Llanowar Elves 1/1 can't block;
Air Elemental 4/4 can block Assault Griffin 3/2. Vanguard 2 + Arbor Elf 1 connect: B 17
(seats mirrored: the attacking player is seat 1 here). -/

-- restriction from the champion `c`: a blocker with less power than c can't block c's side
def champRestrict (g : Game) (c : Nat) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  blocks.filter fun (b, a) =>
    let side := (find g c).map (·.controller)
    !((find g a).map (·.controller) == side && pw g b < pw g c)

def champ : Obj := { id := 1, zone := .battlefield, creature := true, power := 1, toughness := 1, counters := 1 }
def vanguard : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 1 }
def arbor : Obj := { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 1 }
def griffin : Obj := { id := 4, zone := .battlefield, creature := true, power := 3, toughness := 2, flying := true }
def wall : Obj := { id := 5, zone := .battlefield, creature := true, power := 0, toughness := 4, flying := true, defender := true, controller := 2 }
def airEl : Obj := { id := 6, zone := .battlefield, creature := true, power := 4, toughness := 4, flying := true, controller := 2 }
def llan : Obj := { id := 7, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }
def gChamp : Game := { objs := [champ, vanguard, arbor, griffin, wall, airEl, llan], life := 20 }

def blocksC : List (Nat × Nat) := [(5, 2), (7, 3), (6, 4)]

theorem champion_of_lambholt :
    champRestrict gChamp 1 (legalBlocksN gChamp blocksC) = [(6, 4)] ∧
    (let g := combatC gChamp [2, 3, 4] (champRestrict gChamp 1 (legalBlocksN gChamp blocksC)) []
     g.life2 = 17 ∧ (find g 4).map (·.zone) = some .graveyard ∧ g.life = 20) := by decide

/-! testBowerPassage: "creatures with flying can't block creatures you control" (Bower Passage,
controlled by seat 1 here). Angelic Wall (flying) can't block Elite Vanguard 2/1; Elves block
Arbor Elf; Air Elemental (flying) can't block Assault Griffin 3/2; Sentinel Spider 4/4 reach
(no flying) blocks Sky Ruin Drake 2/5 flying. Vanguard 2 + Griffin 3 connect: B 15. -/
def bowerRestrict (g : Game) (side : Nat) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  blocks.filter fun (b, a) =>
    !((find g a).any (·.controller == side) && (find g b).any (·.flying))

def drake : Obj := { id := 8, zone := .battlefield, creature := true, power := 2, toughness := 5, flying := true }
def spider : Obj := { id := 9, zone := .battlefield, creature := true, power := 4, toughness := 4, reach := true, controller := 2 }
def gBower : Game := { objs := [vanguard, arbor, griffin, drake, wall, airEl, llan, spider], life := 20 }
def blocksB : List (Nat × Nat) := [(5, 2), (7, 3), (6, 4), (9, 8)]

theorem bower_passage :
    bowerRestrict gBower 1 (legalBlocksN gBower blocksB) = [(7, 3), (9, 8)] ∧
    (combatC gBower [2, 3, 4, 8] (bowerRestrict gBower 1 (legalBlocksN gBower blocksB)) []).life2 = 15 := by decide
