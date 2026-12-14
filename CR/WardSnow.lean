import CR.WardCost
/-!
# 107.4h snow mana for ward costs on the loop (R30, GAPS 314 rest)

R30 hub: `GameValidStack.wardPay` pays a ward cost's {S} symbols (`wSnow`: the {S} parts of its
mana parts) only from snow mana in the payer's pool (`snowIn`, the same check as casting,
activating and turning face up, GameCast.payS), and the pool's snow record drops by that amount
(`snowAfter`, non-snow mana spent first on the other parts: HOLES R23-1/R24-1 default).
* ward_snow_short: not enough snow mana: nothing is paid, the trigger stays unpaid (118.3)
* ward_snow_record: a paid ward cost lowers the payer's snow record by its {S} count, nobody else's
* wSnow_nil / wSnow_mana / wSnow_other: the count, part by part
-/
namespace CR.WardSnow
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem wSnow_nil : wSnow [] = 0 := rfl
theorem wSnow_mana (k : Cost) (ps : List WPart) : wSnow (.mana k :: ps) = k.snowS + wSnow ps := rfl
theorem wSnow_life (n : Nat) (ps : List WPart) : wSnow (.life n :: ps) = wSnow ps := rfl

/-- THEOREM (107.4h, 118.3, 702.21a): a ward cost with more {S} than snow mana in the pool is not paid -/
theorem ward_snow_short (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat))
    (hst : c.ps.s.stack = x :: rest)
    (hs : snowIn c ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) < wSnow (wardParts R c.ps.s.g x ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0))) :
    wardPay R c = c := by
  unfold wardPay; simp only [hst]
  split
  · split
    · rw [if_neg (by omega)]
    · rfl
  · rfl

/-- THEOREM (107.4h): a paid ward cost spends its {S} count from the payer's snow record only -/
theorem ward_snow_record (R : Rules) (c : CS) (x : Nat × Nat) (rest : List (Nat × Nat)) (g' : Game) (pm : Mana)
    (hst : c.ps.s.stack = x :: rest) (hround : ¬ c.ps.passes + 1 < passLimit R.table.n c.ps.s.g) (hw : isWard x = true)
    (hu : wardCostOf x ≠ wardN - 1) (hc : R.wpay x = true)
    (hp : wpay ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) x.1 (wardParts R c.ps.s.g x ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0)) c.ps.s.g
      (c.pools.getD ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) {}) (R.wpick x) = some (g', pm))
    (hs : wSnow (wardParts R c.ps.s.g x ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0)) ≤ snowIn c ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0)) :
    (wardPay R c).snow = snowAfter c ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0) (wSnow (wardParts R c.ps.s.g x ((ctlOf c.ps.s.g (wardSrc c.ps.s x)).getD 0))) := by
  have hu' : (wardCostOf x != wardN - 1) = true := by simpa using hu
  unfold wardPay
  simp only [hst, hround, decide_false, Bool.not_false, hw, hu', hc, Bool.and_self, ite_true, hp, hs]

end CR.WardSnow
