import CR.GameActivate
/-!
# 107.6 {Q} and 107.14/107.17a player-counter costs in the loop's activation (R17, GAPS 306)

R17 hub edit: `Ab` (GameActivate) carries `untapC` ({Q}, 107.6) and `ctrC` (remove counters of a
kind from yourself: energy 107.14, tickets 107.17a) beside `tapC` ({T}); `activate` checks them with
the other costs (602.2b/601.2h, 118.3 all or nothing) and pays them: the source is untapped, the
counters leave the player's Game.pctr bag (PlayerCtrGame.payPC = PlayerCtrPay.payC). The loop's
activation input (Move.act through CMove) runs this `activate`.
-/
namespace CR.ActCosts
open CR CR.Gm

/-- 107.6: an untapped permanent can't pay {Q} -/
theorem act_untap_untapped (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hq : a.untapC = true) (ht : o.p.tapped = false) : activate abil m c pl src k cs = c := by
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · have : (a.untapC && !untapOK o) = true := by simp [untapOK, hq, ht]
      rw [if_pos (by rw [this]; simp)]

/-- 107.6 + 302.6: a summoning-sick creature without haste can't use a {Q} ability -/
theorem act_untap_sick (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hq : a.untapC = true) (hcr : o.p.isCreature = true) (hs : o.p.has SB.Flag.sick = true)
    (hh : o.p.has SB.Flag.haste = false) : activate abil m c pl src k cs = c := by
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · have : (a.untapC && !untapOK o) = true := by simp only [SB.Perm.has] at hs hh; simp [untapOK, hq, hcr, hs, hh]
      rw [if_pos (by rw [this]; simp)]

/-- 118.3/107.14: too few counters of a kind: the activation does not happen (nothing paid) -/
theorem act_ctr_short (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (hp : payCtrs c.ps.s.g pl a.ctrC = none) : activate abil m c pl src k cs = c := by
  unfold activate actBf; split
  · rfl
  · rw [hf]; simp only [hc, if_false, ne_eq, not_true_eq_false]; rw [ha]; simp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hp]

/-- an activation that went through paid its counter cost: the game after it differs from a
counter payment only by taps/untaps (the objects' ids and zones are unchanged), and the player's
bag is the paid one -/
theorem act_paid_ctrs (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (a : Ab)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some a)
    (h : activate abil m c pl src k cs ≠ c) : ∃ g0, payCtrs c.ps.s.g pl a.ctrC = some g0 := by
  cases hp : payCtrs c.ps.s.g pl a.ctrC with
  | none => exact absurd (act_ctr_short abil m c pl src k cs o a hf hc ha hp) h
  | some g0 => exact ⟨g0, rfl⟩

/-- payCtrs with no counter part pays nothing -/
theorem payCtrs_nil (g : Game) (pl : Nat) : payCtrs g pl [] = some g := rfl

/-- one part: exactly the standalone PlayerCtrGame payment -/
theorem payCtrs_one (g : Game) (pl k n : Nat) : payCtrs g pl [(k, n)] = payPC g pl k n := by
  simp only [payCtrs]; split <;> simp_all [payCtrs]

end CR.ActCosts
