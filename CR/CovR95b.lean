import CR.TransformLoop
import CR.LifeGame
import CR.GameValidStackP6
import CR.DayNightLoop
import CR.TurnBasedLoop
/-!
# R95b leaf sweep: behaviour theorems on the loop's own functions (no hub edit)

* 712.15  a permanent that transforms / converts does not become a new object, and the effects
          that applied to it keep applying: the loop's transform effect leaves the objects (ids,
          zones), the next object id and every recorded continuous effect (P/T, type, colour,
          control, keyword) unchanged (`transform_same_object`)
* 732.2a / 732.2b / 732.2c  the day/night check when a turn starts, read from the loop's own turn
          change (`day_becomes_night`, `night_becomes_day`, `neither_stays`)
* 405.6e / 117.2c  turn-based actions do not use the stack (`tba_no_stack_before_priority`,
          = CR/TurnBasedLoop.tba_no_stack restated under the duplicate rules)
* 118.3b  paying life is done by subtracting the amount from the payer's life total: the life part
          of a ward-type cost (702.21a) as the loop pays it (wpstep, run by wpay) runs an effect after which the payer's
          life total is exactly that much lower; the mana pool is untouched (`pay_life_subtracts`)
-/
namespace CR.CovR95b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.TransformLoop

/-- THEOREM (712.15): transforming or converting a permanent does not make a new object and does
not end any effect that applied to it -/
theorem transform_same_object (can : Game → Nat → Bool) (i : Nat) (g : Game) :
    ((transformE can i).run g).objs = g.objs ∧ ((transformE can i).run g).fresh = g.fresh ∧
    ((transformE can i).run g).pteffs = g.pteffs ∧ ((transformE can i).run g).teffs = g.teffs ∧
    ((transformE can i).run g).ceffs = g.ceffs ∧ ((transformE can i).run g).ctleffs = g.ctleffs ∧
    ((transformE can i).run g).kweffs = g.kweffs := by
  rw [tr_run]; unfold turnOverG; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- THEOREM (118.3b): paying N life subtracts N from the payer's life total (and spends no mana) -/
theorem pay_life_subtracts (pl : Nat) (g : Game) (m : Mana) (ids : List Nat) (n : Nat) (e : EffI) (m' : Mana)
    (r : List Nat) (hl : liveP g pl = true) (hs : shared g = false)
    (ht : ReplGame.traceG g (.prim 0 (.life pl (-(n : Int)))) = [])
    (h : wpstep pl g m ids (.life n) = some (e, m', r)) :
    lifeAt (e.run g) pl = lifeAt g pl - n ∧ m' = m := by
  by_cases hn : n = 0
  · subst n
    simp [wpstep] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [EffI.run, runPrims, prim]
  simp only [wpstep, if_neg hn] at h
  split at h
  · simp only [resolveWardPart_original _ _ _ _ ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    have hlt : pl < g.pls.length := by
      simp only [liveP] at hl
      cases hp : g.pls[pl]? with
      | none => simp [hp] at hl
      | some p => exact (List.getElem?_eq_some_iff.mp hp).1
    by_cases hn : n = 0
    · subst hn; simp [EffI.run, runPrims, prim]
    · have hz : (-(n : Int)) ≠ 0 := by omega
      have key : (EffI.prims 0 [Prim.life pl (-(n : Int))]).run g =
          { setLife g pl (-(n : Int)) with evs := g.evs ++ [.lifeChg pl (-(n : Int))] } := by
        simp [EffI.run, runPrims, prim, hz, hl]
      rw [key]
      have e1 : ∀ g' : Game, shared g' = false → lifeAt g' pl = LifeG.lifeG g' pl := fun g' h => by
        unfold lifeAt lifeV LifeG.lifeG; rw [if_neg (by simp [h])]; cases g'.pls[pl]? <;> rfl
      rw [e1 g hs, e1 ({ setLife g pl (-(n : Int)) with evs := g.evs ++ [.lifeChg pl (-(n : Int))] }) (by simpa [shared, setLife] using hs)]
      show LifeG.lifeG (setLife g pl (-(n : Int))) pl = LifeG.lifeG g pl - n
      rw [LifeG.lifeG_setLife g pl _ hlt]; omega
  · cases h

/-! ## 732.2 the day/night check at the turn change, on the loop -/

open CR.GameValidAll CR.DayNightPrev in
/-- the day/night designation after a step advance of the loop that starts a new turn is the turn
check (dayNightForStep) of the turn that just ended: its active player and the spells that player cast in it -/
theorem turn_change_dn (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (takesUntap : skipsAt R a (fsOf s) = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = dayNightForStep R s := by
  simp [fcstep, hd, hh, hu, takesUntap]

open CR.GameValidAll CR.DayNightPrev in
/-- THEOREM (732.2a): if it is day and the previous turn's active player cast no spells during
that turn, it becomes night as the new turn starts; with one or more spells it stays day -/
theorem day_becomes_night (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (takesUntap : skipsAt R a (fsOf s) = false)
    (nextTurn : (pnext R false (fsOf s)).turn ≠ s.pos.turn)
    (solo : teamTurns s.cc.c.ps.s.g = false)
    (hl : (s.cc.c.ps.s.g.pls[s.pos.active]?).any (fun x => !x.lost) = true) (hday : s.dn = some .day) :
    (s.casts = 0 → (fcstep R ctr cpy dest tgt legal X a s i).dn = some .night) ∧
    (s.casts ≠ 0 → (fcstep R ctr cpy dest tgt legal X a s i).dn = some .day) := by
  rw [turn_change_dn R ctr cpy dest tgt legal X a s i hd hh hu takesUntap]
  constructor <;> intro h <;> simp [dayNightForStep, nextTurn, dayNightCheck, solo, dnTurn, hl, hday, check, h]

open CR.GameValidAll CR.DayNightPrev in
/-- THEOREM (732.2b): if it is night and the previous turn's active player cast two or more spells
during that turn, it becomes day as the new turn starts; with fewer it stays night -/
theorem night_becomes_day (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (takesUntap : skipsAt R a (fsOf s) = false)
    (nextTurn : (pnext R false (fsOf s)).turn ≠ s.pos.turn)
    (solo : teamTurns s.cc.c.ps.s.g = false)
    (hl : (s.cc.c.ps.s.g.pls[s.pos.active]?).any (fun x => !x.lost) = true) (hn : s.dn = some .night) :
    (2 ≤ s.casts → (fcstep R ctr cpy dest tgt legal X a s i).dn = some .day) ∧
    (s.casts < 2 → (fcstep R ctr cpy dest tgt legal X a s i).dn = some .night) := by
  rw [turn_change_dn R ctr cpy dest tgt legal X a s i hd hh hu takesUntap]
  constructor <;> intro h <;> simp [dayNightForStep, nextTurn, dayNightCheck, solo, dnTurn, hl, hn, check] <;> omega

open CR.GameValidAll CR.DayNightPrev in
/-- THEOREM (732.2c): if it is neither day nor night, the check does not happen at the turn change
and it remains neither -/
theorem neither_stays (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false)
    (hu : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .untap)
    (takesUntap : skipsAt R a (fsOf s) = false) (hn : s.dn = none) :
    (fcstep R ctr cpy dest tgt legal X a s i).dn = none := by
  rw [turn_change_dn R ctr cpy dest tgt legal X a s i hd hh hu takesUntap]
  simp [dayNightForStep, dayNightCheck, dnTurn, hn]

open CR.GameValidAll in
/-- THEOREM (405.6e, 117.2c): turn-based actions don't use the stack: they happen automatically as
the step begins, inside the loop's step entry and so before any player would receive priority.
The step entry's action (untap, cleanup, every step but draw) leaves the stack and the list of
waiting triggers exactly as they were. (The draw step's entry is the draw followed by the
state-based-action / trigger window, CR/TurnBasedLoop.draw_step: triggers may be put there.) -/
theorem tba_no_stack_before_priority (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step ≠ .draw) :
    (entW0 R X p s).stack = s.stack ∧ (entW0 R X p s).pend = s.pend :=
  TurnBasedLoop.tba_no_stack R X p s h

end CR.CovR95b
