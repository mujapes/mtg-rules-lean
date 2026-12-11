import CR.GameResult
import CR.DayNightLoop
/-!
# Sweep: rows on existing machine pieces (game result, ...)
-/
namespace CR.CovSweep_Misc
open CR CR.Gm CR.GameValid CR.GameValidAll CR.GameResult

/-- THEOREM (104.3f): a player who has lost the game is never its winner, even when every other player
lost at the same time (the situation where they would both win and lose): the game then ends in a
draw if nobody is left, and in no case is it won by the losing player -/
theorem win_and_lose_loses (n : Nat) (s : FC) (w : Nat) (p : SB.Pl)
    (hp : s.cc.c.ps.s.g.pls[w]? = some p) (hl : p.lost = true) :
    result n s ≠ .win w ∧ (2 ≤ n → GameValidAll.alive n s.cc.c.ps.s.g = [] → result n s = .draw) := by
  refine ⟨fun h => ?_, fun h2 h => all_lost_draw n s h2 h⟩
  have hm := winner_alive n s w h
  simp only [GameValidAll.alive, List.mem_filter, GameValidAll.inGame, hp, Option.any_some, hl, Bool.not_true] at hm
  exact Bool.false_ne_true hm.2

end CR.CovSweep_Misc

namespace CR.CovSweep_Misc
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (732.1a): at the loop's turn check (dnTurn, 502.2) a change of the designation is always
the game losing one designation and gaining the other: day that changes becomes night, night that
changes becomes day (never neither, never both) -/
theorem dn_swap (g : Game) (pl n : Nat) :
    (dnTurn g pl n (some .day) ≠ some .day → dnTurn g pl n (some .day) = some .night) ∧
    (dnTurn g pl n (some .night) ≠ some .night → dnTurn g pl n (some .night) = some .day) := by
  constructor <;> intro h <;> unfold dnTurn at h ⊢ <;> split at h <;> (try exact absurd rfl h) <;>
    simp only [Option.map_some] at h ⊢ <;> unfold DayNightPrev.check at h ⊢ <;> simp_all

end CR.CovSweep_Misc
