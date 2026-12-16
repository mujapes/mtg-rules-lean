import CR.KwRecruit
/-!
# 701.50 connive on the loop's effects (R24)

Built from the same parts as recruit (KwRecruit: `drawE`, `kindOf`), so the two keyword actions
share one draw-then-discard rule:
* 701.50a connive: the controller of permanent t draws a card, then discards a card (`c`, their
          choice, read after the draw); if it was a nonland card, t gets a +1/+1 counter
          (`conniveE pl c t`)
* 701.50b the counter goes on t if t is still on the battlefield; if t is gone nothing is put
          (608.2b, Prim.plus on a missing object does nothing) while the draw/discard still happen
* 701.50d connive N: N draws, N discards (each chosen), one counter per nonland card discarded:
          `conniveN pl cs t` performs all draws before the discards
-/
namespace CR.KwConnive
open CR CR.Gm CR.GameValid CR.KwRecruit

def conniveE (pl c t : Nat) : EffI :=
  .seq (drawE pl) (discardThen pl c fun nonland =>
    if nonland then .prims 0 [.plus t 1] else .prims 0 [])

theorem connive_run (pl c t : Nat) (g : Game) :
    (conniveE pl c t).run g =
      let before := (drawE pl).run g
      let after := (ReplGame.registeredDiscard pl c).run before
      if nonlandInHand before pl c && publicDiscardSince after before.evs.length before.rvl.length c
      then prim 0 after (.plus t 1) else after := by
  simp only [conniveE, EffI.run, discardThen_run]
  split <;> rfl

/-- 701.50a: a nonland discard adds one +1/+1 counter. -/
theorem connive_nonland (pl c t : Nat) (g : Game)
    (nonland : nonlandInHand ((drawE pl).run g) pl c = true)
    (discarded : publicDiscardSince
      ((ReplGame.registeredDiscard pl c).run ((drawE pl).run g)) ((drawE pl).run g).evs.length
      ((drawE pl).run g).rvl.length c = true) :
    (conniveE pl c t).run g =
      prim 0 ((ReplGame.registeredDiscard pl c).run ((drawE pl).run g)) (.plus t 1) := by
  simp [connive_run, nonland, discarded]

/-- 701.50b: the counter requires the conniving permanent to remain on the battlefield. -/
theorem connive_gone (pl c t : Nat) (g : Game)
    (gone : present ((ReplGame.registeredDiscard pl c).run ((drawE pl).run g)) t = false) :
    (conniveE pl c t).run g = (ReplGame.registeredDiscard pl c).run ((drawE pl).run g) := by
  rw [connive_run]
  dsimp only
  split <;> simp [prim, gone]

/-- Process the chosen discards in order, then give the actual nonland count to the continuation. -/
def discardC (pl : Nat) (cs : List Nat) (acc : Nat) (k : Nat → EffI) : EffI :=
  match cs with
  | [] => k acc
  | c :: rest => discardThen pl c fun nonland =>
    discardC pl rest (if nonland then acc + 1 else acc) k

def conniveN (pl : Nat) (cs : List Nat) (t : Nat) : EffI :=
  .seq (ReplGame.drawBatchE pl cs.length)
    (discardC pl cs 0 fun count => .prims 0 [.plus t count])

theorem connive_zero (pl t : Nat) (g : Game) :
    ((conniveN pl [] t).run g).evs = g.evs := by
  simp [conniveN, discardC, ReplGame.drawBatchE, ReplGame.rep, EffI.run, runPrims, prim]

end CR.KwConnive
