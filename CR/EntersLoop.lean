import CR.GameValidAllP5
/-!
# 614.1c / 614.12 "enters tapped" and "enters with +1/+1 counters" on the loop (R27, GAPS 326)

The replacement effects in force are inputs of the game (`Game.entT`, `Game.entP1`: what they do to
object o about to enter; every theorem holds for every value). The loop's battlefield entries read
them as the new object is made (`Game.entO`): a land played (`Gm.toBf`, 305.1) and a resolving
permanent spell (`GameValidStack.moveStackObj` to the battlefield, 608.3).
* 614.12: the permanent ENTERS tapped / with the counters: the new object has them from the start,
  there is no separate tap or counter step (toBf_enters, stack_enters); no event besides the one
  zone event (toBf_event_only)
* 614.1c: no replacement in force: exactly the old entry (entO_none)
* other zones: no change (entO_other)
-/
namespace CR.EntersLoop
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem entO_other (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (h : z ≠ .battlefield) (hn : o.nrm = none) : entO g o z p = p := by   -- R96: a card with alternative sets gets its normal set there (CovR96a.off_stack_normal)
  simp [entO, h, nrmP, hn]

/-- no "enters tapped / with counters" effect for o: the entering permanent is unchanged -/
theorem entO_none (g : Game) (o : GO) (z : Zone) (p : SB.Perm) (ht : g.entT o = false) (hp : g.entP1 o = 0) (hn : o.nrm = none)
    (lore : o.zone = .stack ∨ EntR.loreAdd g.ext o p.kwp = 0) :
    entO g o z p = p := by
  unfold entO; split
  · rcases lore with origin | empty <;> simp [ht, hp, entryLore, roomEntryDesignations, *]
  · simp [nrmP, hn]

/-- THEOREM (614.12, 305.1): a land played enters as a new object (id = the object counter) on the
battlefield, tapped exactly when an "enters tapped" effect applies to it, with the +1/+1 counters
the effects in force give it -/
theorem toBf_enters (g : Game) (o : GO) :
    ∃ n ∈ (toBf g o).objs, n.p.id = g.fresh ∧ n.zone = .battlefield ∧ n.p.tapped = g.entT o ∧ n.p.plus = g.entP1 o := by
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  simp [entO]

/-- THEOREM (614.12, 608.3): a permanent spell resolving onto the battlefield enters tapped / with
counters as the effects in force say -/
theorem stack_enters (g : Game) (t : Nat) (o : GO) (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hH : EntR.sneakTgtV g.ext o.p.id = none) :   -- R9: no 702.190b sneak defender row (sneak taps it: KwEntHook.sneak_loop)
    ∃ n ∈ (moveStackObj g t .battlefield).objs, n.p.id = g.fresh ∧ n.zone = .battlefield ∧
      n.p.tapped = g.entT o ∧ n.p.plus = g.entP1 o := by
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  simp [entS, entO, Game.entH, EntR.allH_tapped, EntR.sneakH_eq, hH]

/-- R54: the +1/+1 counters whatever the resolving-entry hook does (it never touches plus) -/
theorem stack_enters_plus (g : Game) (t : Nat) (o : GO) (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ n ∈ (moveStackObj g t .battlefield).objs, n.p.id = g.fresh ∧ n.zone = .battlefield ∧ n.p.plus = g.entP1 o := by
  unfold moveStackObj; rw [hf]
  refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
  simp [entS, entO]

/-- 614.12: entering tapped is not "becoming tapped": the land play emits only its zone event -/
theorem toBf_event_only (g : Game) (o : GO) : (toBf g o).evs = g.evs ++ [.zone o.p.id g.fresh o.zone .battlefield] := rfl

theorem face_down_own_entry_counters (g : Game) (o : GO) (p : SB.Perm)
    (down : faceDownEntry g o = true) :
    bloodthirstCounters g o = 0 ∧ entryLore g o p = 0 := by
  simp [bloodthirstCounters, entryLore, down]

theorem bloodthirst_fixed (g : Game) (o : GO) (n : Nat)
    (up : faceDownEntry g o = false) (instanceOnly : o.p.kwp = [(bloodthirstFlag, n)])
    (dealt : opponentDamageThisTurn g o.p.ctrl ≠ 0) : bloodthirstCounters g o = n := by
  simp [bloodthirstCounters, up, instanceOnly, dealt]

theorem bloodthirst_variable (g : Game) (o : GO)
    (up : faceDownEntry g o = false) (instanceOnly : o.p.kwp = [(bloodthirstXFlag, 0)]) :
    bloodthirstCounters g o = opponentDamageThisTurn g o.p.ctrl := by
  by_cases dealt : opponentDamageThisTurn g o.p.ctrl = 0 <;>
    simp [bloodthirstCounters, up, instanceOnly, dealt, bloodthirstFlag, bloodthirstXFlag]

theorem bloodthirst_combined (g : Game) (o : GO) (left right : Nat)
    (up : faceDownEntry g o = false)
    (instances : o.p.kwp = [(bloodthirstFlag, left), (bloodthirstFlag, right), (bloodthirstXFlag, 0)])
    (dealt : opponentDamageThisTurn g o.p.ctrl ≠ 0) :
    bloodthirstCounters g o = left + right + opponentDamageThisTurn g o.p.ctrl := by
  simp [bloodthirstCounters, up, instances, dealt, bloodthirstFlag, bloodthirstXFlag, Nat.add_assoc]

end CR.EntersLoop
