import Core
/-! XMage CantAttackOrBlockAloneTest (506.5, 509.1b-c restrictions): Mogg Flunkies 3/3 "can't
attack or block alone". Modelled as restriction filters on the declarations, by id. -/
def aloneAtk (alone : List Nat) (atk : List Nat) : List Nat :=
  if atk.length == 1 then atk.filter (!alone.contains ·) else atk
def aloneBlk (alone : List Nat) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  if blocks.length == 1 then blocks.filter (fun b => !alone.contains b.1) else blocks

def flunk (c : Nat) : Obj := { id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := c }
def vang (c : Nat) : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 1, controller := c }

-- testCantAttackAlone: Flunkies alone stays home untapped, no damage.
-- testCantAttackAlone2 (pair): both attack, 5 damage.
-- testCantBlockAlone: Flunkies can't block Vanguard alone: defender takes 2.
theorem mogg_flunkies :
    (let g := combatAll { objs := [flunk 1, vang 1], life := 20 } (aloneAtk [1] [1]) []
     g.life2 = 20 ∧ (find g 1).map (·.tapped) = some false) ∧
    (combatAll { objs := [flunk 1, vang 1], life := 20 } (aloneAtk [1] [1, 2]) []).life2 = 15 ∧
    (combatAll { objs := [vang 1, flunk 2], life := 20 } [2] (aloneBlk [1] [(1, 2)])).life2 = 18 := by decide

/-! AttackLimitTest.test_LimitOnDeclare_Crawlspace (508.1c restriction): "no more than two
creatures can attack you each combat". Bears 2/2, Lion 2/2, Vanguard 2/1 declared; the third
is dropped: B 16. -/
def limitAtk (n : Nat) (atk : List Nat) : List Nat := atk.take n
def bear3 : Obj := { id := 3, zone := .battlefield, creature := true, power := 2, toughness := 2 }
theorem crawlspace :
    (combatAll { objs := [{ flunk 1 with power := 2, toughness := 2 }, vang 1, bear3], life := 20 }
      (limitAtk 2 [1, 3, 2]) []).life2 = 16 := by decide

/-! test_LimitAndEnterAttacking_Crawlspace (508.4): Kaalia 2/2 + Bears 2/2 declared (the
limit of two is met), then Kaalia's trigger puts Serra Angel 4/4 onto the battlefield
attacking. It was never declared, so Crawlspace doesn't stop it: B 20 - 2 - 2 - 4 = 12.
Modelled: the limit applies to the declared list only; entered attackers are added after. -/
def angel : Obj := { id := 4, zone := .battlefield, creature := true, power := 4, toughness := 4, flying := true }
theorem crawlspace_enter_attacking :
    (combatAll { objs := [{ flunk 1 with power := 2, toughness := 2 }, bear3, angel], life := 20 }
      (limitAtk 2 [1, 3] ++ [4]) []).life2 = 12 := by decide
