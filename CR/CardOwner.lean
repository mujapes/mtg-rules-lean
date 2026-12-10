import CR.Game
/-!
# 108.3 / 108.4 / 108.4a owner and controller of a card on the real Game (GO.owner, holderOf)

108.4: a card has a controller only as a permanent (110.2) or spell (112.2); 108.4a: anything that
asks for the controller of a card that has none uses its owner. `holderOf` is that answer.
-/
namespace CR.Gm

/-- 108.4a: in hand, library, graveyard, exile, command or outside, the "controller" is the owner -/
theorem holder_owner (o : GO) (hb : o.zone ≠ .battlefield) (hs : o.zone ≠ .stack) : holderOf o = o.owner := by
  unfold holderOf; cases hz : o.zone <;> simp_all

/-- 108.4 + 110.2/112.2: a permanent or spell is held by its controller -/
theorem holder_ctrl (o : GO) (h : o.zone = .battlefield ∨ o.zone = .stack) : holderOf o = o.p.ctrl := by
  unfold holderOf; rcases h with h | h <;> simp [h]

/-- 108.4a: only the zone and the owner/controller fields decide; a card's holder ignores every other
characteristic (token flag, copy flag, counters) -/
theorem holder_fields (o o' : GO) (hz : o.zone = o'.zone) (ho : o.owner = o'.owner) (hc : o.p.ctrl = o'.p.ctrl) :
    holderOf o = holderOf o' := by
  unfold holderOf; rw [hz, ho, hc]

/-- 108.3: a card's owner never depends on where it is: moving it between zones (any zone change
that keeps GO.owner) changes the holder only by the 108.4 rule -/
theorem holder_move (o : GO) (z : Zone) (hb : z ≠ .battlefield) (hs : z ≠ .stack) :
    holderOf { o with zone := z } = o.owner := holder_owner { o with zone := z } hb hs

end CR.Gm
