import CR.KwRecruit
/-!
# 121.1 / 121.4 / 704.5b: drawing a card inside an effect (R25, GAPS 323)

The loop's effect draw `EffI.draw pl` (the card-data "draw a card", KwRecruit.drawE): with a card in
pl's library it is the old top-card move to the hand; with none, nothing moves and pl is flagged as
having attempted to draw from an empty library, which the SBA `SB.loses` reads (704.5b), exactly as
the turn draw `drawG` does.
-/
namespace CR.EffDraw
open CR CR.Gm CR.GameValid

/-- 121.1: with a card in the library, the effect draw is the top-card move to the hand -/
theorem draw_some (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = true) (hl : liveP g pl = true) :
    (EffI.draw pl).run g = drawEvG pl ((EffI.first (isZ .library pl) .hand).run g) := by   -- R36 GAPS 345: plus the draw event
  simp [EffI.run, h, hl, entZ, StickerClock.renewSelected_hidden_dest _ _ _ _ (by decide : StickerTrace.keepsStickers .hand = false)]
  congr 1; congr 1; funext o; unfold isZ nbfx fixd nbf
  generalize (holderOf o == pl) = b; generalize o.token = c; generalize o.p.nontrad = d; generalize o.p.nonperm = e
  cases o.zone <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- 121.4: with an empty library nothing moves and the attempt is recorded -/
theorem draw_none (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false) (hl : liveP g pl = true) :
    (EffI.draw pl).run g = drewG g pl := by
  simp [EffI.run, h, hl]

/-- 121.4: drawing from an empty library changes no object, no event, no counter -/
theorem draw_none_objs (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false) (hl : liveP g pl = true) :
    ((EffI.draw pl).run g).objs = g.objs ∧ ((EffI.draw pl).run g).evs = g.evs ∧
      ((EffI.draw pl).run g).fresh = g.fresh := by
  rw [draw_none pl g h hl]; exact ⟨rfl, rfl, rfl⟩

/-- 704.5b: after an effect draw from an empty library the drawing player's flag is set -/
theorem draw_none_flag (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false)
    (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = false) :
    ((EffI.draw pl).run g).pls[pl]? = some { p with drewEmpty := true } := by
  rw [draw_none pl g h (by simp [liveP, hp, hl])]; simp [drewG, hp]

/-- 704.5b: so that player now meets the losing condition (unless already out of the game) -/
theorem draw_none_loses (pl : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false)
    (p : SB.Pl) (hp : g.pls[pl]? = some p) (hl : p.lost = false) :
    ∃ p', ((EffI.draw pl).run g).pls[pl]? = some p' ∧ SB.loses p' = true :=
  ⟨_, draw_none_flag pl g h p hp hl, by simp [SB.loses, hl]⟩

/-- 121.4: no other player is affected -/
theorem draw_none_other (pl q : Nat) (g : Game) (h : g.objs.any (isZ .library pl) = false)
    (hq : q ≠ pl) (hl : liveP g pl = true) : ((EffI.draw pl).run g).pls[q]? = g.pls[q]? := by
  rw [draw_none pl g h hl]; simp [drewG, List.getElem?_modify, Ne.symm hq]

/-- the card-data draw used by recruit/connive (KwRecruit.drawE) is this draw -/
theorem drawE_is_draw (pl : Nat) : KwRecruit.drawE pl = .draw pl := rfl

end CR.EffDraw
