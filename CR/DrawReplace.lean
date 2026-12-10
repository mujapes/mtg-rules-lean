import CR.GameValidStackP7
/-!
# 121.6, 121.6a, 121.4 on the loop's draw (R34)

The loop draws through `drawC X ap g` (GameValidStackP7): if a draw replacement applies
(`RCtx.drawR`, 614.11) its effect happens instead; otherwise the top card of the library goes to the
hand (drawG). With an empty library the plain draw only records the attempt (Pl.drewEmpty, read by
the 704.5b state-based action, 121.4).
* 121.6/121.6a: a replaced draw is replaced whatever the library holds, also when it is empty:
  the replacement runs and the draw (and so the attempt from an empty library) never happens
* 121.4: an unreplaced draw from an empty library marks the player for the 704.5b loss, and does
  nothing else
-/
namespace CR.DrawReplace
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (121.6, 121.6a, 614.11): a draw replacement applies whether or not a card could be drawn -/
theorem replaced (X : RCtx) (ap : Nat) (g : Game) (e : EffI) (h : X.drawR g ap = some e) :
    drawC X ap g = e.run g := by
  simp [drawC, h]

/-- THEOREM (121.4): an unreplaced draw from an empty library only records the attempt -/
theorem empty_marks (X : RCtx) (ap : Nat) (g : Game) (h : X.drawR g ap = none)
    (he : drawL ap g.fresh g.objs = none) :
    drawC X ap g = { g with pls := g.pls.modify ap fun p => { p with drewEmpty := true } } := by
  simp [drawC, h, drawG, he]

/-- THEOREM (121.1, 121.2): an unreplaced draw with a card available moves exactly one card, with its zone event, then the draw event -/
theorem one_card (X : RCtx) (ap : Nat) (g : Game) (h : X.drawR g ap = none) (r : List GO × Event)
    (hd : drawL ap g.fresh g.objs = some r) :
    (drawC X ap g).evs = g.evs ++ [r.2, drawEv ap] ∧ (drawC X ap g).fresh = g.fresh + 1 := by   -- R36: plus the draw event (GAPS 345)
  simp [drawC, h, drawG, drawEvG, hd]

end CR.DrawReplace
