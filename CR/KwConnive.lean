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
          `conniveN pl cs t` with the discards' kinds read as each is discarded
-/
namespace CR.KwConnive
open CR CR.Gm CR.GameValid CR.KwRecruit

def conniveE (pl c t : Nat) : EffI :=
  .seq (drawE pl) (.look (fun g => kindOf g c) (fun b =>
    if b = 0 then .prims 0 [] else .seq (.move c .graveyard) (if b = 1 then .prims 0 [.plus t 1] else .prims 0 [])))

theorem connive_run (pl c t : Nat) (g : Game) :
    (conniveE pl c t).run g =
      let g1 := (drawE pl).run g
      (if kindOf g1 c = 0 then EffI.prims 0 [] else .seq (.move c .graveyard)
        (if kindOf g1 c = 1 then .prims 0 [.plus t 1] else .prims 0 [])).run g1 := rfl

/-- 701.50a: a nonland card discarded: the conniving permanent gets one +1/+1 counter -/
theorem connive_nonland (pl c t : Nat) (g : Game) (h : kindOf ((drawE pl).run g) c = 1) :
    (conniveE pl c t).run g = prim 0 ((EffI.move c .graveyard).run ((drawE pl).run g)) (.plus t 1) := by
  rw [connive_run]; simp only [h]; rfl

/-- 701.50a: a land card discarded: no counter -/
theorem connive_land (pl c t : Nat) (g : Game) (h : kindOf ((drawE pl).run g) c = 2) :
    (conniveE pl c t).run g = (EffI.move c .graveyard).run ((drawE pl).run g) := by
  rw [connive_run]; simp only [h]; rfl

/-- nothing discarded under that name: only the draw -/
theorem connive_none (pl c t : Nat) (g : Game) (h : kindOf ((drawE pl).run g) c = 0) :
    (conniveE pl c t).run g = (drawE pl).run g := by
  rw [connive_run]; simp only [h]; rfl

/-- 701.50b/608.2b: if the conniving permanent has left the battlefield, no counter is put
(the draw and discard still happen) -/
theorem connive_gone (pl c t : Nat) (g : Game) (h : kindOf ((drawE pl).run g) c = 1)
    (hg : present ((EffI.move c .graveyard).run ((drawE pl).run g)) t = false) :
    (conniveE pl c t).run g = (EffI.move c .graveyard).run ((drawE pl).run g) := by
  rw [connive_nonland pl c t g h]; simp [prim, hg]

/-- connive and recruit are the same draw/discard rule with a different reward -/
theorem connive_recruit_same_discard (pl c t : Nat) (sol : SB.Perm) (g : Game) (h : kindOf ((drawE pl).run g) c = 2) :
    (conniveE pl c t).run g = (recruitE pl c sol).run g := by
  rw [connive_land pl c t g h, recruit_land pl c sol g h]

/-- 701.50d connive N: one connive per chosen discard, in order (each draw/discard pair is its own
step; the counters add up: one per nonland discard) -/
def conniveN (pl : Nat) (cs : List Nat) (t : Nat) : EffI := cs.foldr (fun c e => .seq (conniveE pl c t) e) (.prims 0 [])

theorem conniveN_nil (pl t : Nat) (g : Game) : (conniveN pl [] t).run g = g := rfl

theorem conniveN_cons (pl c : Nat) (cs : List Nat) (t : Nat) (g : Game) :
    (conniveN pl (c :: cs) t).run g = (conniveN pl cs t).run ((conniveE pl c t).run g) := rfl

/-- 701.50e: connive 0 does nothing at all (no draw, no discard, no event) -/
theorem connive_zero (pl t : Nat) (g : Game) : ((conniveN pl [] t).run g).evs = g.evs := rfl

end CR.KwConnive
