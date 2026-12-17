import CR.KwPlotForetell
import CR.FaceDownLoop
/-!
# 702.143a / 406.3 foretell: the foretold card is exiled FACE DOWN (R50, GAPS 340)

No hub edit: Game.down is keyed by object id in any zone (FaceDownLoop, 406.3), so the card that
the special action exiled (new id j) is turned face down there; its owner may look at it (406.3a:
Game.dlook, card knowledge only as far as the model has it: the look permission row); the lasting
permission of KwPlotForetell (foretellE / grantR) lets the owner cast it for k after the turn ends.
* fd_down: the foretold card is face down in exile with the given profile
* fd_look: its owner may look at it
* fd_not_now / fd_grant: not castable this turn; the owner's permission is recorded, and on a later
  turn `later_found` finds it while it remains in exile (cast through the existing lcast path)
-/
namespace CR.KwForetellDown
open CR CR.Gm CR.GameValid CR.Airbend CR.KwPlotForetell CR.FaceDownLoop

/-- 702.143a after the exile move (new id j): face down, its owner ow may look, foretold for k -/
def foretoldG (j ow : Nat) (prof : (Int × Int) × Nat) (k : Cost) (g : Game) : Game :=
  grantR j k true false (pileG j (g.cleanups, 143) [ow] (turnDown g j prof))

theorem grantR_down (t k l s) (g : Game) : (grantR t k l s g).down = g.down ∧ (grantR t k l s g).dlook = g.dlook ∧
    (grantR t k l s g).cleanups = g.cleanups := by
  unfold grantR; split <;> exact ⟨rfl, rfl, rfl⟩

theorem base_objs (j ow prof) (g : Game) : (pileG j (g.cleanups, 143) [ow] (turnDown g j prof)).objs = g.objs := by
  unfold pileG turnDown; split <;> rfl

/-- THEOREM (702.143a, 406.3): the foretold card is face down in exile with profile prof -/
theorem fd_down (j ow prof k) (g : Game) (h : downOf g j = none) : downOf (foretoldG j ow prof k g) j = some prof := by
  unfold foretoldG; unfold downOf; rw [(grantR_down _ _ _ _ _).1]
  show downOf (turnDown g j prof) j = some prof
  rw [turnDown_new g j prof h]; simp [downOf]

/-- THEOREM (406.3a): its owner may look at it -/
theorem fd_look (j ow prof k) (g : Game) : mayLook (foretoldG j ow prof k g) ow j = true := by
  unfold foretoldG mayLook; rw [(grantR_down _ _ _ _ _).2.1]; simp [pileG]

/-- THEOREM (702.143a): not castable during the turn it was foretold -/
theorem fd_not_now (j ow prof k) (g : Game) (pl : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == j && o.zone == .exile) = some o)
    (adventure : adventureFor (turnDown g j prof) pl j = false)
    (prepared : preparedFor (turnDown g j prof) pl j = false) :
    findLast (foretoldG j ow prof k g) pl j = none := by
  unfold foretoldG
  apply not_now _ _ _ _ _ o
  · rw [base_objs]
    exact hf
  · exact adventure
  · exact prepared

/-- THEOREM (702.143a): the owner's lasting permission for k, restricted to a later turn; on a later
turn `KwPlotForetell.later_found` finds the card while it remains in exile -/
theorem fd_grant (j ow prof k) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == j && o.zone == .exile) = some o) :
    lastRestr (foretoldG j ow prof k g) j = some (j, g.cleanups, true, false) ∧ (o.owner, j, k) ∈ (foretoldG j ow prof k g).lcast := by
  have hf' : (pileG j (g.cleanups, 143) [ow] (turnDown g j prof)).objs.find? (fun o => o.p.id == j && o.zone == .exile) = some o := by
    rw [base_objs]; exact hf
  have hc : (pileG j (g.cleanups, 143) [ow] (turnDown g j prof)).cleanups = g.cleanups := by unfold pileG turnDown; split <;> rfl
  have := grantR_restr j k true false _ o hf'
  rw [hc] at this; exact this

/-- The owner can identify each still-exiled foretold card in the order
the cards were foretold, using its id and its recorded casting cost. -/
def foretoldChoices (g : Game) (owner : Nat) : List (Nat × Cost) :=
  g.dpile.reverse.filterMap fun (id, _, reason) =>
    if reason == 143 then
      (objById g id).bind fun o =>
        if o.zone == .exile && o.owner == owner then
          ((g.lcast.find? fun (player, card, _) => player == owner && card == id).map
            (fun (_, _, cost) => (id, cost)))
        else none
    else none

theorem foretold_choice_order (g : Game) (owner id : Nat) (cost : Cost) (o : GO)
    (found : objById g id = some o) (exile : o.zone = .exile) (owned : o.owner = owner)
    (grant : (g.lcast.find? fun (player, card, _) => player == owner && card == id) =
      some (owner, id, cost)) :
    foretoldChoices { g with dpile := (id, g.cleanups, 143) :: g.dpile } owner =
      foretoldChoices g owner ++ [(id, cost)] := by
  have same : objById { g with dpile := (id, g.cleanups, 143) :: g.dpile } = objById g := rfl
  simp [foretoldChoices, List.filterMap_append, same, found, exile, owned, grant]

end CR.KwForetellDown
