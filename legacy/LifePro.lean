import Core2
def bf (id p t : Nat) (c : Nat := 1) : Obj := { id := id, zone := .battlefield, creature := true, power := p, toughness := t, controller := c }
-- "protection from creatures": every creature is colour 1; Beloved Chaplain (id 2) has pro-1
def cCre : Colors := { col := fun _ => 1, prot := fun i => if i == 2 then [1] else [] }
-- XMage LifelinkInCombatTest.testDamagePrevented: Sunstriker 2/2 lifelink blocked by Chaplain: A 20, B 20
-- testSomeDamagePreventedTrample: Scion 4/4 trample lifelink, 1 to Chaplain (prevented) 3 tramples: A 23, B 17
theorem xm_lifelink_prevented :
    (let g := combatPro cCre { objs := [{ bf 1 2 2 with lifelink := true }, bf 2 1 1 2], life := 20 } [1] [(2, 1)]
     g.life = 20 ∧ g.life2 = 20) ∧
    (let g := combatPro cCre { objs := [{ bf 1 4 4 with trample := true, lifelink := true }, bf 2 1 1 2], life := 20 } [1] [(2, 1)]
     g.life = 23 ∧ g.life2 = 17) := by decide
-- control: same combatPro, nobody protected, Scion vs Grizzly Bears: XMage says A 24
def cNone : Colors := { col := fun _ => 1, prot := fun _ => [] }
theorem xm_lifelink_control : (combatPro cNone { objs := [{ bf 1 4 4 with trample := true, lifelink := true }, bf 2 2 2 2], life := 20 } [1] [(2, 1)]).life = 24 := by decide
