import CR.GameCosts
/-!
# R101: 119.4b, paying 0 life never fails, whatever the payer's life total
-/
namespace CR.SplitR101a5
open CR CR.Gm

/-- 119.4b: in every game, a cost whose next action is "pay 0 life" goes on to the rest of the
payment, for any life total of the payer (also 0 or less) -/
theorem pay_zero_life (g : Game) (pl : Nat) (as : List CAct) :
    payAll g pl (.life 0 :: as) = payAll (doPay g pl (.life 0)) pl as := by
  simp [payAll, canPay]

end CR.SplitR101a5
