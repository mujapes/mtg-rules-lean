import CR.GameEff
/-!
# Combat damage step on the combined game (510.1-510.2, 510.4)

* 510.1a an unblocked attacker assigns damage equal to its power to the player it attacks
* 510.1c a blocked attacker assigns its damage among its blockers (a choice; Combat.lean
         decides legality); blockers assign their power to the attacker they block
* 510.2  all dealt at once (GameCombat.combat_any_order), then SBAs (Window)
* 510.4  first/double strike: which creatures deal damage in each step (Strike.strikeSteps)
`asg` = the chosen assignment: (source id, target object id or player, amount).
-/
namespace CR.Gm

def toPrim : Nat × Tgt × Nat → Prim
  | (_, .obj t, n) => .dmg t n
  | (_, .pl p, n) => .dmgPl p n true

/-- 510.4 + 702.16d: an assignment deals damage iff its source deals damage in this step and the
target (object or player) has no protection from the source (live: Game.protDmg, protDmgPl) -/
def dealsNow (g : Game) (dealers : List Nat) (a : Nat × Tgt × Nat) : Bool :=
  dealers.contains a.1 && match a.2.1 with
    | .obj t => !protDmg g a.1 t
    | .pl p => !protDmgPl g a.1 p

/-- one combat damage step: only the sources that deal damage in this step (510.4) do. -/
def damageStep (g : Game) (dealers : List Nat) (asg : List (Nat × Tgt × Nat)) : Game :=
  runPrims 0 g ((asg.filter (dealsNow g dealers)).map toPrim)

/-- 510.4: a creature not dealing damage in this step changes nothing by its assignment. -/
theorem nondealer_ignored (g : Game) (dealers : List Nat) (asg : List (Nat × Tgt × Nat)) (a : Nat × Tgt × Nat)
    (h : dealers.contains a.1 = false) :
    damageStep g dealers (a :: asg) = damageStep g dealers asg := by
  simp only [damageStep, List.filter_cons, dealsNow, h, Bool.false_and]; rfl

/-- 510.1a + 120.3a: an unblocked attacker's damage to a player is a (legacy unsourced: src 0; the loop uses damageStepR with the real source) damage event plus a life-loss event of
exactly its amount (nothing else happens to the player), unless the player has protection from it. -/
theorem unblocked_hits_player (g : Game) (src p n : Nat) (hn : n ≠ 0) (hp : protDmgPl g src p = false) (hl : liveP g p = true) :
    (damageStep g [src] [(src, .pl p, n)]).evs = g.evs ++ [.dmgPl 0 p n true, .lifeChg p (-(n : Int))] := by
  simp [damageStep, dealsNow, hp, runPrims, toPrim, prim, hn, hl, setLife]

/-- combat damage never moves or creates objects; deaths happen only in the SBA check after. -/
theorem damage_step_keeps_ids (g : Game) (dealers : List Nat) (asg : List (Nat × Tgt × Nat)) :
    (damageStep g dealers asg).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  (runPrims_keeps_ids 0 _ g).1

end CR.Gm
