import CR.GameValidStackP7

/-!
# GAP 143 (702.14c): landwalk quality = predicate over land characteristics:
subtype / type / supertype, negation ("nonbasic"), conjunction ("snow swamp"). Unblockable iff the
defending player controls SOME land satisfying it.
# GAP 144 (702.15e): damage dealt simultaneously by several lifelink sources = one life-gain
EVENT PER SOURCE (so "whenever you gain life" triggers once per source), total unchanged.
-/
namespace CR.WalkLifelink

inductive Q | has (s : String) | non (q : Q) | both (a b : Q)

def sat (chars : List String) : Q → Bool
  | .has s => chars.contains s
  | .non q => !sat chars q
  | .both a b => sat chars a && sat chars b

def unblockable (q : Q) (defLands : List (List String)) : Bool := defLands.any (sat · q)

theorem walk_needs_land (q : Q) : unblockable q [] = false := rfl
theorem walk_mono (q : Q) (l : List String) (ls) (h : sat l q = true) : unblockable q (l :: ls) = true := by
  simp [unblockable, h]
example : unblockable (.both (.has "Snow") (.has "Swamp")) [["Swamp"]] = false := rfl
example : unblockable (.non (.has "Basic")) [["Basic","Forest"], ["Urborg"]] = true := rfl

/-- per-source events from a simultaneous damage batch: (source, damage, lifelink) -/
def gainEvents (batch : List (Nat × Nat × Bool)) : List Nat :=
  (batch.filter (fun b => b.2.2 && b.2.1 > 0)).map (·.2.1)

def sum : List Nat → Nat := List.foldr (· + ·) 0

theorem one_event_per_source (batch) : (gainEvents batch).length = (batch.filter (fun b => b.2.2 && b.2.1 > 0)).length := by
  simp [gainEvents]

example : gainEvents [(1,2,true),(2,3,true),(3,4,false)] = [2,3] := rfl
example : sum (gainEvents [(1,2,true),(2,3,true)]) = 5 := rfl

open CR.Gm CR.GameValidStack

private def combatLifelinkFixture : Game :=
  let creature (id : Nat) : SB.Perm :=
    { id := id, ctrl := 0, tough := 3, damage := 0, dt := false, legend := false,
      name := id, creatureOrBattle := true, kw := 2 ^ SB.Flag.lifelink }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .battlefield, p := creature 1 }, { zone := .battlefield, p := creature 2 }]
    pls := [player, player], fresh := 3 }

/-- The actual combat damage step records two independent gains for
two lifelink sources even though their controller and recipient agree. -/
theorem combatLifelinkSeparateSources :
    let after := damageStepR {} combatLifelinkFixture [1, 2] [(1, .pl 1, 2), (2, .pl 1, 3)]
    after.evs =
      [.dmgPl 1 1 2 true, .lifeChg 1 (-2), .lifeChg 0 2,
        .dmgPl 2 1 3 true, .lifeChg 1 (-3), .lifeChg 0 3] := by
  have accepted : ([(1, Tgt.pl 1, 2), (2, Tgt.pl 1, 3)] :
      List (Nat × Tgt × Nat)).filter (dealsNow combatLifelinkFixture [1, 2]) =
      [(1, .pl 1, 2), (2, .pl 1, 3)] := by
    simp [dealsNow, protDmgPl, protPl, protQ, lsAllPl, LayerMap.pass_nil, chars, order, List.mergeSort, combatLifelinkFixture, objById]
  unfold GameValidStack.damageStepR combatDamageEvents
  rw [accepted]
  have events : shMerge combatLifelinkFixture (mergeDamageAssignments [(1, Tgt.pl 1, 2), (2, Tgt.pl 1, 3)]) [] =
      [(1, Tgt.pl 1, 2), (2, Tgt.pl 1, 3)] := by decide
  rw [events]
  dsimp only
  have batched : batchedLifelinkSources combatLifelinkFixture [(1, Tgt.pl 1, 2), (2, Tgt.pl 1, 3)] = [] := by decide
  rw [batched]
  simp only [List.foldl_cons, List.foldl_nil]
  simp (disch := decide) [applyCombatDamage,
    combatReplacements, absorbCombatRows,
    ReplGame.absorbAmounts, combatLifelinkFixture, kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase,
    downNow, kwPEffsOf, keywordBanMask, l1, l1Hit, lsAllK, l1G, rowsK,
    chars, order, List.mergeSort, onBf, applyBatchedLifelink, dealtBy] <;> decide

private def preventOneOnBlocker : RCtx :=
  { reps := fun _ _ =>
      [{ tag := 0, tier := 5
         applies := fun | .dmg 2 _ => true | _ => false
         rewrite := fun | .dmg 2 amount => some (.dmg 2 (amount - 1)) | event => some event }] }

/-- One lifelink creature hitting both a creature and a player gains
life once for the damage actually dealt to both. -/
theorem combatLifelinkMultipleRecipients :
    let after := damageStepR preventOneOnBlocker combatLifelinkFixture [1] [(1, .obj 2, 2), (1, .pl 1, 3)]
    after.evs = [.dmgObj 1 2 1, .dmgPl 1 1 3 true, .lifeChg 1 (-3), .lifeChg 0 4] := by
  have accepted : ([(1, Tgt.obj 2, 2), (1, Tgt.pl 1, 3)] :
      List (Nat × Tgt × Nat)).filter (dealsNow combatLifelinkFixture [1]) =
      [(1, .obj 2, 2), (1, .pl 1, 3)] := by
    simp (disch := decide) [dealsNow, protDmg, protFrom, protDmgPl, protPl, protQ,
      lsAllPl, LayerMap.pass_nil, combatLifelinkFixture, objById, kwP6_eq, lsAllP,
      lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf, keywordBanMask,
      l1, l1Hit, lsAllK, l1G, rowsK, chars, order, List.mergeSort] <;> decide
  unfold GameValidStack.damageStepR combatDamageEvents
  rw [accepted]
  have events : shMerge combatLifelinkFixture (mergeDamageAssignments [(1, Tgt.obj 2, 2), (1, Tgt.pl 1, 3)]) [] =
      [(1, Tgt.obj 2, 2), (1, Tgt.pl 1, 3)] := by decide
  rw [events]
  dsimp only
  have batched : batchedLifelinkSources combatLifelinkFixture [(1, Tgt.obj 2, 2), (1, Tgt.pl 1, 3)] = [1] := by decide
  rw [batched]
  simp only [List.foldl_cons, List.foldl_nil]
  simp (disch := decide) [applyCombatDamage,
    combatReplacements, absorbCombatRows, ReplGame.absorbAmounts, combatLifelinkFixture,
    kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf, keywordBanMask,
    l1, l1Hit, lsAllK, l1G, rowsK, chars, order, List.mergeSort, onBf, applyBatchedLifelink, dealtBy] <;> decide

end CR.WalkLifelink
