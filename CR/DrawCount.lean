import CR.StartHand
import CR.DrawEvent
/-!
# 121.2: several draws are that many individual draws, counted by the draw events (R36, after GAPS 345)

* 121.2 "Cards may only be drawn one at a time. If a player is instructed to draw multiple cards, that
  player performs that many individual card draws."
Since R36 each draw of the loop emits its own event Gm.drawEv pl (CR/DrawEvent). Drawing k cards
(StartHand.drawK, the opening hand of 103.5 included) from a library of at least k cards adds exactly k
draw events of that player, one per card, and none of any other player.
-/
namespace CR.DrawCount
open CR CR.Gm CR.Zones405 CR.StartHand

/-- the number of draw events of player pl in the game's log -/
def nDraws (g : Game) (pl : Nat) : Nat := g.evs.count (drawEv pl)

theorem drawEv_inj (a b : Nat) (h : a ≠ b) : drawEv a ≠ drawEv b := by
  simp [drawEv]; omega

/-- THEOREM (121.2, one draw): a draw from a nonempty library adds one draw event of that player and none
of anyone else -/
theorem draw_adds_one (pl : Nat) (g : Game) (h : 0 < libSize g pl) (q : Nat) :
    nDraws (drawG pl g) q = nDraws g q + (if q = pl then 1 else 0) := by
  have hs := draw_some pl g h
  cases hd : drawL pl g.fresh g.objs with
  | none => simp [hd] at hs
  | some r =>
    obtain ⟨old, he⟩ := DrawEvent.turn_draw_event pl g r hd
    unfold nDraws; rw [he]
    by_cases hq : q = pl
    · subst hq; simp [List.count_append, drawEv]
    · have hne : drawEv pl ≠ drawEv q := drawEv_inj pl q (Ne.symm hq)
      simp [List.count_append, hq, drawEv, List.count_cons]
      intro h'; exact hne (by simp [drawEv]; omega)

/-- THEOREM (121.2): drawing k cards from a library of at least k is k individual draws: k draw events of
that player -/
theorem drawK_adds (pl : Nat) : ∀ (k : Nat) (g : Game), k ≤ libSize g pl →
    nDraws (drawK pl k g) pl = nDraws g pl + k
  | 0, g, _ => by simp [drawK]
  | k + 1, g, h => by
    have ih := drawK_adds pl k g (by omega)
    have hl := (drawK_counts pl k g (by omega)).1
    have e : drawK pl (k + 1) g = drawG pl (drawK pl k g) := by
      simp only [drawK]; rw [range_succ_foldl]
    rw [e, draw_adds_one pl _ (by omega) pl]; simp; omega

/-- THEOREM (121.2): a player's draws add no draw event of any other player -/
theorem drawK_others (pl q : Nat) (hq : q ≠ pl) : ∀ (k : Nat) (g : Game), k ≤ libSize g pl →
    nDraws (drawK pl k g) q = nDraws g q
  | 0, g, _ => by simp [drawK]
  | k + 1, g, h => by
    have ih := drawK_others pl q hq k g (by omega)
    have hl := (drawK_counts pl k g (by omega)).1
    have e : drawK pl (k + 1) g = drawG pl (drawK pl k g) := by
      simp only [drawK]; rw [range_succ_foldl]
    rw [e, draw_adds_one pl _ (by omega) q, if_neg hq]; simpa using ih

/-- THEOREM (103.5 + 121.2): the opening hand of seven is seven draws -/
theorem opening_seven_draws (pl : Nat) (g : Game) (h : 7 ≤ libSize g pl) :
    nDraws (Pregame.draw7 pl g) pl = nDraws g pl + 7 := by
  rw [draw7_eq]; exact drawK_adds pl 7 g h

end CR.DrawCount
