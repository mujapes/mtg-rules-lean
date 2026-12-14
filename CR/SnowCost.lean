import CR.GameCast
import CR.CostReduce
/-!
# 107.4h: the snow mana symbol {S} in costs (R24 hub 3, GAPS 314)

R24 hub edit: `Cost.snowS` (Casting) counts the {S} symbols of a cost. `Casting.pay` pays them like
generic mana (one mana of any type each); `GameCast.payS` (used by the loop's cast, by castFrom,
flashback, commander casting and activated abilities) refuses the payment unless the caster's pool
holds that much snow mana (`snowIn`, 106.11/107.4h), and the snow record then drops by the {S}
amount (`snowAfter`).
Which mana pays the rest of the cost is 601.2h the player's choice; the record follows the R23-1
DEFAULT (non-snow mana first): it can only under-count snow left after a cost that the player
paid partly with snow mana by choice, never let an {S} be paid without snow. A payer-chosen split
needs an extra CMove argument (GAPS 314).
* 107.4h  {S} needs snow mana (payS_short, cast_snow_short); without {S} nothing changes (payS_nosnow)
* 107.4h  generic reductions don't touch {S} (red_keeps_snow, total_keeps_snow)
* 601.2h  the pool loses exactly colored + generic + {S} (cast_ok in GameCast)
* the record: the payer's snow part drops by the {S} amount, others unchanged (snowAfter_*)
-/
namespace CR.SnowCost
open CR CR.Gm

/-- 107.4h: not enough snow mana for the {S} part: no payment -/
theorem payS_short (c : CS) (pl : Nat) (k : Cost) (h : snowIn c pl < k.snowS) : payS c pl k = none := by
  simp [payS, Nat.not_le.2 h]

/-- 107.4h: enough snow mana: the payment is the ordinary one ({S} counted with generic) -/
theorem payS_enough (c : CS) (pl : Nat) (k : Cost) (h : k.snowS ≤ snowIn c pl) :
    payS c pl k = pay (c.pools.getD pl {}) k.allMana := by simp [payS, h]

/-- 107.4h on the loop's cast: a hand spell whose {S} can't be paid with snow mana is not cast -/
theorem cast_snow_short (cost sorc m) (c : CS) (pl i : Nat) (o : GO) (hf : findHand c.ps.s.g pl i = some o)
    (h : snowIn c pl < (cost o.p.name).snowS) : cast cost sorc m c pl i = c :=
  cast_unpaid cost sorc m c pl i o hf (payS_short c pl _ h)

/-- an empty pool (500.4) pays no {S} -/
theorem empty_no_S (c : CS) (pl : Nat) (k : Cost) (hk : 0 < k.snowS) (he : (c.pools.getD pl {}).total = 0) :
    payS c pl k = none := by
  apply payS_short; unfold snowIn; rw [he]; simpa using hk

/-- 107.4h: generic reductions never change the {S} part -/
theorem red_keeps_snow (k r : Cost) : (k.redBy r).snowS = k.snowS := rfl

theorem total_keeps_snow (k : Cost) (i r : Nat) : (totalCost k i r).snowS = k.snowS := rfl

/-- the snow record after paying {S} -/
theorem snowAfter_pl (c : CS) (pl s : Nat) : snowAfter c pl s pl = c.snow pl - s := by simp [snowAfter]

theorem snowAfter_other (c : CS) (pl s q : Nat) (h : q ≠ pl) : snowAfter c pl s q = c.snow q := by
  simp [snowAfter, h]

theorem snowAfter_zero (c : CS) (pl : Nat) : snowAfter c pl 0 = c.snow := by
  funext q; unfold snowAfter; split <;> simp_all

/-- 601.2h + 107.4h: a successful payment spends colored + generic + {S} mana -/
theorem payS_conserves (c : CS) (pl : Nat) (k : Cost) (p' : Mana) (h : payS c pl k = some p') :
    p'.total + k.allMana.colored.total + (k.allMana.generic + k.allMana.snowS) = (c.pools.getD pl {}).total :=
  pay_conserves _ _ _ (payS_pay h)

/-- and the {S} part really was there as snow mana -/
theorem payS_had_snow (c : CS) (pl : Nat) (k : Cost) (p' : Mana) (h : payS c pl k = some p') :
    k.snowS ≤ snowIn c pl := by
  unfold payS at h; split at h
  · assumption
  · cases h

end CR.SnowCost
