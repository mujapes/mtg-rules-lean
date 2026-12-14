import CR.DrawCount
import CR.SeatOKP2
/-!
# 121.2b "can't draw more than one card each turn" on the loop's draw (R37) — a LEAF

"Some effects say that a player can't draw more than one card each turn. Such an effect applies to
individual card draws." The loop draws through `drawC X ap g` (the draw step's draw, the .draw move),
which first asks the draw replacement RCtx.drawR (614.11). `oneDraw lim X` adds the restriction there:
card data `lim g pl` (such an effect applies to pl now); the draws of pl this turn are the draw events
(Gm.drawEv, R36) logged since the turn began (Game.tst, R30).
* second_nothing: a limited player who drew this turn draws nothing more (each individual draw is checked)
* first_as_before: a limited player who has not drawn this turn draws as without the effect
* unlimited_as_before: a player the effect does not apply to draws as before
* oneDraw_ok: the context keeps the seat condition the loop's invariants need (RCtxOK)
-/
namespace CR.DrawLimit
open CR CR.Gm CR.GameValid CR.GameValidStack CR.SeatOK

/-- the draws of pl this turn: draw events since the turn began -/
def drawsTurn (g : Game) (pl : Nat) : Nat := (g.evs.drop g.tst).count (drawEv pl)

/-- the replaced draw: nothing happens -/
def noDraw : EffI := .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 121.2b: the draw replacement with the one-card-per-turn restriction in front of X's own -/
def oneDraw (lim : Game → Nat → Bool) (X : RCtx) : RCtx :=
  { X with drawR := fun g pl => if lim g pl && decide (1 ≤ drawsTurn g pl) then some noDraw else X.drawR g pl }

/-- THEOREM (121.2b): a limited player who already drew a card this turn draws nothing -/
theorem second_nothing (lim X) (g : Game) (pl : Nat) (hl : lim g pl = true) (hd : 1 ≤ drawsTurn g pl) :
    drawC (oneDraw lim X) pl g = g := by
  simp [drawC, oneDraw, hl, hd, noDraw, EffI.run]

/-- THEOREM (121.2b): before their first draw of the turn the draw happens as without the effect -/
theorem first_as_before (lim X) (g : Game) (pl : Nat) (hd : drawsTurn g pl = 0) :
    drawC (oneDraw lim X) pl g = drawC X pl g := by
  simp [drawC, oneDraw, hd]

/-- THEOREM: a player the effect does not apply to draws as before -/
theorem unlimited_as_before (lim X) (g : Game) (pl : Nat) (hl : lim g pl = false) :
    drawC (oneDraw lim X) pl g = drawC X pl g := by
  simp [drawC, oneDraw, hl]

/-- THEOREM: the restriction introduces no player (the loop's seat invariant still applies) -/
theorem oneDraw_ok {n : Nat} (lim X) (h : RCtxOK n X) : RCtxOK n (oneDraw lim X) := by
  refine ⟨?_, h.2⟩
  intro g ap e he
  simp only [oneDraw] at he
  split at he
  · cases he; trivial
  · exact h.1 g ap e he

end CR.DrawLimit
