import Core
/-! Attacking planeswalkers (506.1, 508.1b, 510.1b, 306.8, 704.5i), first cut. An attacker in
`atW` attacks planeswalker `w` instead of the player; unblocked, its combat damage removes
that much loyalty; a planeswalker with 0 loyalty goes to the graveyard.
Model: loyalty lives in a side table (Core.olean is frozen); the combat is Core's combatAll,
and an unblocked walker-attacker's damage is moved from the player's life to the walker.
Holes: trample over a blocker into a walker, first strike + walker, redirection. -/
def unblocked (blocks : List (Nat × Nat)) (a : Nat) : Bool := !blocks.any (·.2 == a)

structure PWRes where
  g : Game
  loyalty : Nat

def combatW (g : Game) (atP : List Nat) (atW : List Nat) (blocks : List (Nat × Nat)) (loy : Nat) : PWRes :=
  let g' := combatAll g (atP ++ atW) blocks
  let toW := (atW.filter (unblocked blocks)).foldl (fun s a => s + pw g a) 0
  { g := { g' with life2 := g'.life2 + toW }, loyalty := loy - toW }

def walkerDead (r : PWRes) : Bool := r.loyalty == 0

-- XMage AttackPlaneswalkerTest.testAttackPlaneswalker: Giant Tortoise 1/4 attacks Kiora
-- (loyalty 2): Kiora at 1, both players at 20, Tortoise alive.
def tortoise : Obj := { id := 1, zone := .battlefield, creature := true, power := 1, toughness := 4 }
theorem attack_kiora :
    let r := combatW { objs := [tortoise], life := 20 } [] [1] [] 2
    r.loyalty = 1 ∧ r.g.life = 20 ∧ r.g.life2 = 20 ∧ !walkerDead r := by decide

-- mixed: a 3/3 at the player and the Tortoise at Kiora: player 17, Kiora 1; a 2/2 at Kiora kills it.
def bear : Obj := { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3 }
theorem attack_mixed :
    (let r := combatW { objs := [tortoise, bear], life := 20 } [2] [1] [] 2
     r.g.life2 = 17 ∧ r.loyalty = 1) ∧
    walkerDead (combatW { objs := [{ bear with power := 2 }], life := 20 } [] [2] [] 2) := by decide

/-! Trample into a planeswalker (702.19c): a blocked trampler attacking a walker assigns its
excess to the walker, not the player. combatW above only moved UNBLOCKED damage; this version
moves everything the walker-attackers dealt past their blockers: total player damage minus
what the player-attackers alone deal. (Hole: assumes the player-attackers' damage doesn't
depend on the walker-attackers, e.g. no shared blockers or first-strike kills between them.) -/
def combatW2 (g : Game) (atP atW : List Nat) (blocks : List (Nat × Nat)) (loy : Nat) : PWRes :=
  let g' := combatAll g (atP ++ atW) blocks
  let gP := combatAll g atP (blocks.filter fun b => atP.contains b.2)
  let toW : Nat := (gP.life2 - g'.life2).toNat
  { g := { g' with life2 := g'.life2 + toW }, loyalty := loy - toW }

def trampler : Obj := { id := 3, zone := .battlefield, creature := true, power := 5, toughness := 5, trample := true }
def chump : Obj := { id := 4, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 }
theorem trample_into_walker :
    -- old combatW: the 3 trample damage wrongly hits the player
    (combatW { objs := [trampler, chump], life := 20 } [] [3] [(4, 3)] 3).g.life2 = 17 ∧
    -- combatW2: it goes to the walker (loyalty 3 -> 0, dies); player untouched
    (let r := combatW2 { objs := [trampler, chump], life := 20 } [] [3] [(4, 3)] 3
     r.g.life2 = 20 ∧ walkerDead r) ∧
    -- agrees with combatW on the earlier unblocked cases
    (combatW2 { objs := [tortoise, bear], life := 20 } [2] [1] [] 2).loyalty = 1 := by decide
