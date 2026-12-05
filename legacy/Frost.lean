import Core
/-! XMage AttackBlockRestrictionsTest.testWallofFrost (502.3 + "doesn't untap during its
controller's next untap step"): Craw Wurm 6/4 attacks, Wall of Frost 0/7 blocks; the Wurm is
frozen, stays tapped through its controller's next untap step, untaps the one after. -/
def wurm : Obj := { id := 1, zone := .battlefield, creature := true, power := 6, toughness := 4 }
def wallF : Obj := { id := 2, zone := .battlefield, creature := true, power := 0, toughness := 7, controller := 2 }
-- Wall of Frost's block trigger, applied after combat: freeze what it blocked
def frost (g : Game) (blocks : List (Nat × Nat)) (wall : Nat) : Game :=
  { g with objs := g.objs.map fun o => if blocks.contains (wall, o.id) then { o with frozen := true } else o }

theorem wall_of_frost :
    let g := frost (combatAll { objs := [wurm, wallF], life := 20 } [1] [(2, 1)]) [(2, 1)] 2
    g.life = 20 ∧ g.life2 = 20 ∧
    (find (untapAll g 1) 1).map (·.tapped) = some true ∧
    (find (untapAll (untapAll g 1) 1) 1).map (·.tapped) = some false := by decide
