import CR.EffWinLose
import CR.Pregame
/-!
# R101: 103.8 (the starting player's turn comes first), 104.2b (an effect wins the game),
104.4c (an effect makes the game a draw)
-/
namespace CR.SplitR101a3
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.EffWinLose

/-- 103.8: after the pregame procedure the first turn is the starting player's -/
theorem first_turn_starting (n start sh0 ml) (s : FC) :
    (Pregame.pregame n start sh0 ml s).pos.active = start % n :=
  (Pregame.pregame_start n start sh0 ml s).1

/-- 104.2b: the effect "pl wins the game" leaves pl in the game and every other player lost -/
theorem effect_wins (pl : Nat) (g : Game) :
    ((winE pl).run g).pls[pl]? = g.pls[pl]? ∧
    ∀ q p, q ≠ pl → g.pls[q]? = some p → ((winE pl).run g).pls[q]? = some { p with lost := true } :=
  ⟨win_self pl g, fun q p hq hp => win_others pl g q hq p hp⟩

/-- 104.4c: the effect "the game is a draw" ends the game as a draw and makes no player lose -/
theorem effect_draw (g : Game) : isDraw (drawE.run g) = true ∧ (drawE.run g).pls = g.pls :=
  ⟨draw_ends g, draw_pls g⟩

end CR.SplitR101a3
