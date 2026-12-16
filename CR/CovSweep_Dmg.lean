import CR.DmgLoop
import CR.EffDmg
import CR.GameValidStackP7
/-!
# Sweep: the damage event comes last (120.4d)

The machine's damage with replacement and prevention (Gm.primRD, used by combat damage and by effect
damage through EffDmg) first applies the 616.1 replacement/prevention loop (`replace`), then the
write-back of used shields (`wbG`), and only then deals the (modified) damage with Gm.primD, which logs
the damage event.
-/
namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- 120.4d: the event and its counter losses use the damage dealt
after replacement and prevention effects. -/
theorem damage_events (sp : SB.Perm) (pick) (rs : List (Rep Prim)) (src t n : Nat) (g : Game) (q : Prim)
    (hq : nullP q = false) :
    ((replace pick rs q).1 = some (.dmg t n) → n ≠ 0 →
      dmgAt (wbG (replTrace pick rs q) g) t = true → shieldedAt (wbG (replTrace pick rs q) g) t = false →
      sp.has SB.Flag.lifelink = false →
      (primRD sp pick rs src g q).evs = (wbG (replTrace pick rs q) g).evs ++
        damageObjectEvents (wbG (replTrace pick rs q) g) src t n) ∧
    ((replace pick rs q).1 = none → (primRD sp pick rs src g q).evs = (wbG (replTrace pick rs q) g).evs) := by
  constructor
  · intro hr hn hd hs hl
    simp only [primRD, hq, Bool.false_eq_true, ite_false, hr, primD, hn, hd, hs, hl, false_or,
      Bool.not_true, Bool.not_false, ite_false, Bool.false_and, Bool.true_and, damageObject_evs]
  · intro hr
    simp only [primRD, hq, Bool.false_eq_true, ite_false, hr]


end CR.CovSweep_Dmg

namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- THEOREM (615.12a): a prevention effect that applies to an unpreventable damage event (it rewrites the
event to the same event: nothing is prevented) is applied once: it is removed from the effects still to
apply, and the 616.1 loop continues with the same event without it, instead of invoking it again -/
theorem unpreventable_once {ε : Type} (pick : List (Rep ε) → ε → Nat) (n : Nat) (rs : List (Rep ε)) (e : ε)
    (c : Rep ε) (cs : List (Rep ε)) (hc : cands rs e = c :: cs)
    (hr : ((c :: cs).getD (pick (c :: cs) e) c).rewrite e = some e) :
    replaceF pick (n + 1) rs e = replaceF pick n (rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) e) c).tag)) e ∧
    ((c :: cs).getD (pick (c :: cs) e) c) ∉ rs.filter (·.tag != ((c :: cs).getD (pick (c :: cs) e) c).tag) := by
  refine ⟨by simp only [replaceF, hc, hr], fun h => ?_⟩
  simp at h

end CR.CovSweep_Dmg

namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- THEOREM (609.7c): the effect-damage path (EffDmg) sees the source's properties wherever the source
is: an object in any zone (a permanent, a spell on the stack, a card in a graveyard) is read as it is
now; only a source that no longer exists is read from its last-known information. So a static
prevention or replacement "from [quality] sources" (a reps table testing srcK) applies to permanents with
the quality and to sources not on the battlefield with it -/
theorem source_any_zone (g : Game) (i : Nat) :
    (∀ o, g.objs.find? (·.p.id == i) = some o → EffDmg.srcK g i = o.p) ∧
    (g.objs.find? (·.p.id == i) = none → EffDmg.srcK g i = srcOf g i) := by
  constructor
  · intro o h; simp [EffDmg.srcK, h]
  · intro h; simp [EffDmg.srcK, h]

end CR.CovSweep_Dmg

namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- a list with one element read at any index (default that element) is that element -/
theorem getD_single {α : Type} (r : α) (i : Nat) : [r].getD i r = r := by
  cases i <;> simp

/-- THEOREM (615.8): "prevent the next time source s would deal damage": the replacement/prevention effects
read for damage from a source (RCtx.reps / the rs of the damage path) hold one shield r for source s while
its record is alive. The next instance of damage from s is prevented entirely (whatever its amount: only
the write-back happens, no damage); damage from any other source is dealt normally; and once the
write-back has used the shield up (its record no longer alive), the following instances from s are dealt
normally -/
theorem next_instance (alive : Game → Bool) (s : Nat) (r : Rep Prim) (sp : SB.Perm) (pick) (src : Nat) (g : Game) (q q' : Prim)
    (ha : ∀ e, r.applies e = true) (hr : ∀ e, r.rewrite e = none) (hq : nullP q = false) :
    let reps : Game → SB.Perm → List (Rep Prim) := fun g sp => if sp.id = s ∧ alive g = true then [r] else []
    (sp.id = s → alive g = true → primRD sp pick (reps g sp) src g q = wbG (replTrace pick [r] q) g) ∧
    (sp.id ≠ s → primRD sp pick (reps g sp) src g q = primD sp src g q) ∧
    (alive (wbG (replTrace pick [r] q) g) = false →
      primRD sp pick (reps (wbG (replTrace pick [r] q) g) sp) src (wbG (replTrace pick [r] q) g) q' =
        primD sp src (wbG (replTrace pick [r] q) g) q') := by
  intro reps
  refine ⟨fun hs hal => ?_, fun hs => ?_, fun hw => ?_⟩
  · have hc : cands [r] q = [r] := by simp [cands, ha]
    have h1 : (replace pick [r] q).1 = none := by
      simp only [replace, List.length_singleton, replaceF, hc, getD_single, hr]
    simp only [reps, hs, hal, and_self, ite_true, primRD, hq, Bool.false_eq_true, ite_false, h1]
  · simp only [reps, hs, false_and, ite_false]
    exact rd_none sp pick [] src g q (fun _ h => by cases h)
  · simp only [reps, hw, Bool.false_eq_true, and_false, ite_false]
    exact rd_none sp pick [] src _ q' (fun _ h => by cases h)

end CR.CovSweep_Dmg

namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- THEOREM (120.7): a prevention effect "from a source of your choice": the source is chosen as the
effect resolves (608.2d: Game.picks for the player's choice key k) and the shield read for damage applies
to damage from that source only: from the chosen source the instance is prevented, from any other source
it is dealt normally -/
theorem chosen_source (alive : Game → Bool) (pl k : Nat) (r : Rep Prim) (sp : SB.Perm) (pick) (src : Nat) (g : Game) (q : Prim)
    (ha : ∀ e, r.applies e = true) (hr : ∀ e, r.rewrite e = none) (hq : nullP q = false) (hal : alive g = true) :
    let reps : Game → SB.Perm → List (Rep Prim) := fun g sp => if sp.id = g.picks (pl, k) ∧ alive g = true then [r] else []
    (sp.id = g.picks (pl, k) → primRD sp pick (reps g sp) src g q = wbG (replTrace pick [r] q) g) ∧
    (sp.id ≠ g.picks (pl, k) → primRD sp pick (reps g sp) src g q = primD sp src g q) := by
  intro reps
  have h := next_instance alive (g.picks (pl, k)) r sp pick src g q q ha hr hq
  exact ⟨fun hs => h.1 hs hal, fun hs => h.2.1 hs⟩

end CR.CovSweep_Dmg

namespace CR.CovSweep_Dmg
open CR CR.Gm

/-- absorb N on creature t as a prevention effect: damage to t is reduced by N -/
def absorbRep (tag tier t N : Nat) : Rep Prim :=
  { tag := tag, tier := tier,
    applies := fun e => match e with | .dmg t' n => t' == t && n != 0 | _ => false,
    rewrite := fun e => match e with | .dmg t' n => some (.dmg t' (n - N)) | e => some e }

/-- THEOREM (702.64a): absorb N: when a source would deal n > N damage to the creature with absorb, N of it
is prevented: the damage event and its results use n - N -/
theorem absorb_prevents (tag tier t N n : Nat) (sp : SB.Perm) (pick) (src : Nat) (g : Game) (hn : N < n)
    (hd : dmgAt (wbG (replTrace pick [absorbRep tag tier t N] (.dmg t n)) g) t = true)
    (hs : shieldedAt (wbG (replTrace pick [absorbRep tag tier t N] (.dmg t n)) g) t = false)
    (hl : sp.has SB.Flag.lifelink = false) :
    (primRD sp pick [absorbRep tag tier t N] src g (.dmg t n)).evs =
      (wbG (replTrace pick [absorbRep tag tier t N] (.dmg t n)) g).evs ++
        damageObjectEvents (wbG (replTrace pick [absorbRep tag tier t N] (.dmg t n)) g) src t (n - N) := by
  have hap : (absorbRep tag tier t N).applies (.dmg t n) = true := by simp [absorbRep]; omega
  have hc : cands [absorbRep tag tier t N] (.dmg t n) = [absorbRep tag tier t N] := by simp [cands, hap]
  have h1 : (replace pick [absorbRep tag tier t N] (.dmg t n)).1 = some (.dmg t (n - N)) := by
    simp only [replace, List.length_singleton, replaceF, hc, getD_single]; rfl
  exact (damage_events sp pick _ src t (n - N) g (.dmg t n) (by simp [nullP]; omega)).1 h1 (by omega) hd hs hl

open CR.GameValidStack CR.GameValid

theorem absorb_instances_separate (amounts : Game → GO → List Nat) (g : Game)
    (source firstTag : Nat) :
    (absorbCombatRows amounts g source firstTag).length =
      ((g.objs.filter onBf).map (fun o => (amounts g o).length)).sum := by
  simp [absorbCombatRows, List.length_flatMap, List.map_map, Function.comp_def]

private def absorbCombatExample : Game :=
  let creature (id : Nat) (keywords : List (Nat × Nat)) : SB.Perm :=
    { id := id, ctrl := 0, tough := 10, damage := 0, dt := false, legend := false,
      name := id, creatureOrBattle := true, kwp := keywords }
  { objs := [{ zone := .battlefield, p := creature 1 [] },
      { zone := .battlefield, p := creature 2 [] },
      { zone := .battlefield, p := creature 3 [(ReplGame.absorbBit, 1), (ReplGame.absorbBit, 2)] }]
    pls := [], fresh := 4 }

example :
    let g := damageStepR {} absorbCombatExample [1, 2]
      [(1, .obj 3, 2), (1, .obj 3, 3), (2, .obj 3, 5)]
    (findBf g 3).map (·.p.damage) = some 4 := by
  have accepted :
      ([(1, Tgt.obj 3, 2), (1, Tgt.obj 3, 3), (2, Tgt.obj 3, 5)] :
        List (Nat × Tgt × Nat)).filter (dealsNow absorbCombatExample [1, 2]) =
      [(1, .obj 3, 2), (1, .obj 3, 3), (2, .obj 3, 5)] := by
    simp (disch := decide) [dealsNow, protDmg, protFrom, objById, absorbCombatExample,
      kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf, keywordBanMask,
      l1, l1Hit, lsAllK, l1G, rowsK, chars, order, List.mergeSort, ReplGame.absorbBit,
      SB.Flag.protection] <;> decide
  unfold GameValidStack.damageStepR combatDamageEvents
  rw [accepted]
  have events : shMerge absorbCombatExample (mergeDamageAssignments [(1, Tgt.obj 3, 2), (1, Tgt.obj 3, 3), (2, Tgt.obj 3, 5)]) [] =
      [(1, Tgt.obj 3, 5), (2, Tgt.obj 3, 5)] := by decide
  rw [events]
  dsimp only
  have batched : batchedLifelinkSources absorbCombatExample [(1, Tgt.obj 3, 5), (2, Tgt.obj 3, 5)] = [] := by decide
  rw [batched]
  simp only [List.foldl_cons, List.foldl_nil]
  simp (disch := decide) [applyCombatDamage,
    combatReplacements, absorbCombatRows,
    ReplGame.absorbAmounts, absorbCombatExample, kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase,
    downNow, kwPEffsOf, keywordBanMask, l1, l1Hit, lsAllK, l1G, rowsK,
    chars, order, List.mergeSort, onBf, ReplGame.absorbBit] <;> decide


/-- An ordinary effect uses the same two absorb instances. Each
prevention appears separately in the canonical event log. -/
theorem effectAbsorbInstances :
    let after := (ReplGame.replT (.prims 1 [.dmg 3 5])).run absorbCombatExample
    (findBf after 3).map (·.p.damage) = some 2 ∧
      (after.evs.filter (fun e => match e with
        | .ext tag _ => tag == ReplGame.prevTag
        | _ => false)).length = 2 := by
  have instances : ReplGame.absorbRows absorbCombatExample =
      [ReplGame.absorbRow absorbCombatExample 13 3 1,
        ReplGame.absorbRow absorbCombatExample 16 3 2] := by
    simp (disch := decide) [ReplGame.absorbRows, ReplGame.absorbAmounts, absorbCombatExample,
      kwP6_eq, lsAllP, lsTag, keywordBanTag, kwpBase, downNow, kwPEffsOf,
      keywordBanMask, l1, l1Hit, lsAllK, l1G, rowsK, chars, order,
      List.mergeSort, onBf, ReplGame.absorbBit] <;> rfl
  have candidates : ReplGame.effectDamageRows absorbCombatExample =
      ReplGame.rows absorbCombatExample ++ [ReplGame.absorbRow absorbCombatExample 13 3 1,
        ReplGame.absorbRow absorbCombatExample 16 3 2] := by
    rw [ReplGame.effectDamageRows, instances]
    rfl
  have counted : ReplGame.countPreventionAttempts absorbCombatExample = false := rfl
  simp only [ReplGame.replT, List.foldr_cons, List.foldr_nil, ReplGame.replacePrimitive,
    ReplGame.isDmg, ite_true, EffDmg.seq_run, EffI.run, ReplGame.lookL_run, candidates,
    ReplGame.effectDamageWriteBack, ReplGame.prevLog, ReplGame.prevEvs, ReplGame.prevRowAt,
    ReplGame.damageWritebackTrace, counted, Bool.false_eq_true, ite_false, instances]
  have outcome :
      (ReplOne.repl (ReplGame.pickG absorbCombatExample)
        (ReplGame.rows absorbCombatExample ++
          [ReplGame.absorbRow absorbCombatExample 13 3 1,
            ReplGame.absorbRow absorbCombatExample 16 3 2])
        (.prim 1 (.dmg 3 5))).1 = some (.prim 1 (.dmg 3 2)) := by rfl
  rw [outcome]
  simp only [ReplGame.dec_enc, ReplGame.decodePrimitive, ReplGame.dkG, EffI.run]
  decide +kernel

end CR.CovSweep_Dmg
