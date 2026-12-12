import CR.GameCosts
/-!
# 107.5 {T}, 107.6 {Q}, 107.14/107.17a counter costs as parts of the real cost payment (GameCosts)

* 107.5  {T}: tap this permanent; an already tapped one can't pay it
* 107.6  {Q}: untap this permanent; an already untapped one can't pay it
* 302.6  (both) a creature's {T}/{Q} ability needs continuous control since its controller's most
         recent turn began (flag `sick` clear) or haste
* 107.14/107.17a {E}, tickets: paid from the player's counters on the Game (Game.pctr, PlayerCtrGame)
All theorems over every game state.
-/
namespace CR.Gm

/-- 107.5: an already tapped permanent can't pay {T} -/
theorem tapS_tapped (g : Game) (pl i : Nat) (h : ∀ o ∈ g.objs, o.p.id = i → o.p.tapped = true) :
    canPay g pl (.tapS i) = false := by
  simp only [canPay, List.any_eq_false]; intro o ho; have := h o ho; by_cases hi : o.p.id = i <;> simp_all

/-- 107.6: an already untapped permanent can't pay {Q} -/
theorem untapS_untapped (g : Game) (pl i : Nat) (h : ∀ o ∈ g.objs, o.p.id = i → o.p.tapped = false) :
    canPay g pl (.untapS i) = false := by
  simp only [canPay, List.any_eq_false]; intro o ho; have := h o ho; by_cases hi : o.p.id = i <;> simp_all

/-- 302.6 for {T}: a summoning-sick creature without haste can't pay -/
theorem tapS_sick (g : Game) (pl i : Nat)
    (h : ∀ o ∈ g.objs, o.p.id = i → o.p.isCreature = true ∧ o.p.has SB.Flag.sick = true ∧ o.p.has SB.Flag.haste = false) :
    canPay g pl (.tapS i) = false := by
  simp only [canPay, List.any_eq_false]; intro o ho
  by_cases hi : o.p.id = i
  · obtain ⟨a, b, c⟩ := h o ho hi; simp only [SB.Perm.has] at b c; simp [symOK, SB.Perm.has, a, b, c]
  · simp [hi]

/-- 302.6 for {Q}: the same -/
theorem untapS_sick (g : Game) (pl i : Nat)
    (h : ∀ o ∈ g.objs, o.p.id = i → o.p.isCreature = true ∧ o.p.has SB.Flag.sick = true ∧ o.p.has SB.Flag.haste = false) :
    canPay g pl (.untapS i) = false := by
  simp only [canPay, List.any_eq_false]; intro o ho
  by_cases hi : o.p.id = i
  · obtain ⟨a, b, c⟩ := h o ho hi; simp only [SB.Perm.has] at b c; simp [symOK, SB.Perm.has, a, b, c]
  · simp [hi]

/-- 107.5/107.6: only the controller of the permanent can pay its {T}/{Q} -/
theorem tapS_ctrl (g : Game) (pl i : Nat) (h : ∀ o ∈ g.objs, o.p.id = i → o.p.ctrl ≠ pl) :
    canPay g pl (.tapS i) = false ∧ canPay g pl (.untapS i) = false := by
  constructor <;> (simp only [canPay, List.any_eq_false]; intro o ho; by_cases hi : o.p.id = i <;> simp_all)

/-- 302.6: a non-creature permanent is never held back by summoning sickness -/
theorem symOK_noncreature (o : GO) (h : o.p.isCreature = false) : symOK o = true := by simp [symOK, h]

/-- 107.6: paying {Q} untaps (the permanent was tapped: one untap event) -/
theorem untapS_event (g : Game) (pl i : Nat) (o : GO) (hf : findBf g i = some o) (ht : o.p.tapped = true) :
    (doPay g pl (.untapS i)).evs = g.evs ++ [.tap i false] := tap_event g i false o hf (by simp [ht]) rfl

/-- 107.14/107.17a + 118.3: a counter cost is payable iff the player has that many -/
theorem pctr_can (g : Game) (pl k n : Nat) : canPay g pl (.pctr k n) = decide (n ≤ g.pctr pl k) := rfl

/-- 107.14/107.17a: paying removes exactly n counters of that kind from the payer (PlayerCtrPay
connected through the real cost payment) -/
theorem pctr_pays (g : Game) (pl k n : Nat) (h : n ≤ g.pctr pl k) :
    (doPay g pl (.pctr k n)).pctr pl k = g.pctr pl k - n := by
  cases e : payPC g pl k n with
  | none => exfalso; unfold payPC CR.PlayerCtrPay.payC at e; simp [h] at e
  | some g' => simp only [doPay, e, Option.getD_some]; exact payPC_removes g pl k n g' e

/-- a counter cost leaves the board alone -/
theorem pctr_board (g : Game) (pl k n : Nat) : (doPay g pl (.pctr k n)).objs = g.objs := by
  cases e : payPC g pl k n with
  | none => simp [doPay, e]
  | some g' => simp only [doPay, e, Option.getD_some]; exact (payPC_bag g pl k n g' e).choose_spec.2.2.2.1

end CR.Gm
