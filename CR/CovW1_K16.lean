import CR.SettledBoard
/-!
# W1 K16: 704.5v (Siege at defense 0) on the settled board

Re-credit (W1): the ledger credited 704.5v to BattleSBA.nonsiege_zero_defense, whose content is the
non-Siege rule 704.5w. 704.5v is the Siege rule: when the state-based actions are done, no Siege with
defense 0 that is not the source of a triggered ability still waiting (Perm.chapterPending) is on the
battlefield. The pending-source exception is BattleSBA.siege_pending_stays. Quantified over every game.
-/
namespace CR.CovW1_K16
open CR CR.Gm CR.SettledBoard

/-- THEOREM (704.5v): on a board where no state-based action applies, every Siege with defense 0 is the
source of an ability that has triggered but not yet left the stack -/
theorem siege_zero_gone (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hs : o.siege = true) (hc : o.chapterPending = false) : o.defense ≠ 0 := by
  intro hd
  have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hd, hs, hc]
  rw [nodies g h o ho] at hx; cases hx

end CR.CovW1_K16
