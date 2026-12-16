import CR.ReplRules
import CR.ReplDmg
import CR.ReplStack
/-!
# Core item 2, round 6: the rules of the new paths through the one step (614.9, 614.10a, 615.12, 614.6/614.12)

All stated on the definitions the loop runs (ReplGame.rowRep / rows / replG, GameValidAllP2.advStepX,
GameValidStack.leaveStack, GameValidStack.damageStepR via ReplDmg.primGR).
-/
namespace CR.ReplR6
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.ReplOne CR.ReplGame

/-- THEOREM (615.12): while a "can't be prevented" row in force matches a damage event, no prevention row
of the game applies to it (its shield is not reduced either: it is no candidate, so no trace, no write-back) -/
theorem cant_prevent (g : Game) (k : Nat) (r : RRow) (e : REv) (hp : prevK r e = true) (hn : noPrev g e = true) :
    (rowRep g k r).applies e = false := by
  simp [rowRep, hp, hn]

/-- THEOREM (615.12): the "can't be prevented" marker itself is never a replacement candidate -/
theorem marker_idle (g : Game) (k : Nat) (r : RRow) (e : REv) (h : r.act = 10) : (rowRep g k r).applies e = false := by
  simp [rowRep, h]

/-- THEOREM (614.9): a redirection to a permanent that is no longer a creature, planeswalker or battle on the
battlefield does not apply: the damage is not redirected -/
theorem redirect_gone (g : Game) (k : Nat) (r : RRow) (e : REv) (h3 : r.act = 3) (hy : r.y ≠ 1)
    (hg : dmgAt g r.x.toNat = false) : (rowRep g k r).applies e = false := by
  have : redirOK g r e = false := by simp [redirOK, h3, hy, hg]
  simp [rowRep, this]

theorem wbG_ext_ne (tr : List (Nat × Nat × Nat)) (g : Game) (s : Nat) (hs : s ≠ rTag) : (ReplGame.wbG tr g).ext s = g.ext s := by
  unfold ReplGame.wbG; split
  · rfl
  · simp [hs]

/-- THEOREM (614.10 / 614.10a on the loop): a skipped step is passed with the game's store written back by
the one step's trace on the skip event (a one-shot "skip your next" row that applied is gone); nothing else
of the game changes -/
theorem skip_wb_only_ext (g : Game) (pl : Nat) (st : Step) :
    ∃ e, skipWb g pl st = { g with ext := e } ∧ ∀ s, s ≠ rTag → s ≠ skTag → e s = g.ext s := by
  refine ⟨_, rfl, fun s hs hk => ?_⟩
  show (if s = skTag then _ else _) = _
  rw [if_neg hk]; exact wbG_ext_ne _ _ _ hs

/-- THEOREM (614.10a): a one-shot skip row that applied leaves the store (wbRow on a used `once` row) -/
theorem skip_once_gone (tr : List (Nat × Nat × Nat)) (row : List Int) (i bef aft : Nat) (r : RRow)
    (ht : tr.find? (·.1 == 3 * i) = some (3 * i, bef, aft)) (hp : parse row = some r) (ha : r.act ≠ 1) (ho : r.once = true) :
    wbRow tr (row, i) = none := by
  unfold wbRow; rw [ht, hp]; simp [ha, ho]

/-- THEOREM (614.6 / 614.12 / 616.1b on the loop): a spell leaving the stack goes where the one step on the
game's rows sends it (when a row gives a zone other than the stack / outside), with the rows' entry
modifications -/
theorem leave_dest (g : Game) (t : Nat) (z z' : Zone) (m : EntM)
    (hs : ReplStack.onSt g t = true) (hr : replG g (.move t .stack z {}) = some (.move t .stack z' m))
    (hok : ReplStack.okZ z' = true) :
    ReplStack.outZ g t z = ReplStack.enterBackResult g t z' m := by
  exact ReplStack.outZ_moved _ _ _ _ _ hs hr hok

/-- THEOREM (510.2 / 615.7 on the loop): every combat damage event is the one per-event step on the card
data's rows and the game's stored rows (stateful included), read from the current game -/
theorem combat_event (X : RCtx) (g : Game) (ds : List Nat) (asg : List (Nat × Tgt × Nat)) :
    damageStepR X g ds asg =
      let events := combatDamageEvents g ds asg
      let batched := batchedLifelinkSources g events
      let dealt := events.foldl (applyCombatDamage X g batched) g
      batched.foldl (applyBatchedLifelink g (dealt.evs.drop g.evs.length)) dealt := rfl

end CR.ReplR6
