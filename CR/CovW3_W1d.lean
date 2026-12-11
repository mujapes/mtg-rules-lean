import CR.Discover
/-!
# W3 warm-up: the discovered card (701.57c)

On the machine's discover (Discover.discover = the dig Dig.dig with Discover.takeE): when the top card
is a hit (a nonland card with mana value N or less, the final card exiled) it is exiled (new id = the
object counter) and recorded as discovered (Game.disc) BEFORE the cast-or-hand choice; the record is
kept by everything after it (the choice and putting the misses on the bottom), so it is the discovered
card whichever way it went.
-/
namespace CR.CovW3_W1d
open CR CR.Gm CR.GameValid CR.Discover

theorem move_disc (t : Nat) (z : Zone) (g : Game) : ((EffI.move t z).run g).disc = g.disc := by
  simp only [EffI.run]; split
  · rfl
  · unfold entZ; split <;> (unfold moveFirst; split <;> rfl)

theorem backE_disc (pl : Nat) : ∀ (ms acc : List Nat) (g : Game), ((Dig.backE pl ms acc).run g).disc = g.disc
  | [], acc, g => rfl
  | m :: r, acc, g => by
    show ((Dig.backE pl r (acc ++ [g.fresh])).run ((EffI.move m .library).run g)).disc = g.disc
    rw [backE_disc pl r _ _, move_disc]

/-- THEOREM (701.57c, 701.57b): when the final card exiled is a hit, it is recorded as the discovered card
and stays recorded whether the player then casts it or puts it into their hand -/
theorem discovered_card (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat)
    (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 1) :
    ((digE pl k kb N isLand mv smv (f + 1) ms).run g).disc =
      ((EffI.first (isZ .library pl) .exile).run g).disc ++ [(pl, g.fresh)] := by
  rw [dig_hit pl k kb N isLand mv smv f ms g h, take_first, backE_disc]
  have hch : ∀ (o : Nat → EffI), (∀ i y, ((o i).run y).disc = y.disc) → ∀ y imp d n (fe : Game → Nat → Bool),
      ((EffI.choose pl k imp d n fe o).run y).disc = y.disc := fun o ho y imp d n fe => ho _ _
  rw [hch _ (fun i y => by
    show ((if (i == 0) = true then grantFree pl g.fresh else EffI.move g.fresh .hand).run y).disc = y.disc
    split
    · rfl
    · exact move_disc _ _ _)]
  rfl

end CR.CovW3_W1d
