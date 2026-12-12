import CR.GameCosts
/-!
# 118.10 each payment pays one cost; 118.3 no paying with what is not there (on GameCosts)

* 118.10 "a player can't sacrifice just one creature to activate the activated abilities of two
         permanents that each require sacrificing a creature as a cost": once a permanent is
         sacrificed to pay, it can't pay again (it is a new object in another zone, 400.7)
* 118.3  a permanent tapped to pay a cost can't be tapped to pay another
* so a cost list that names the same permanent twice is never paid (payAll = none: all or nothing)
Hypotheses: object ids are unique in the game and the next fresh id is not in use (the invariant
the whole-game validity proofs keep).
-/
namespace CR.CostOnce
open CR CR.Gm

def Uniq (g : Game) : Prop := ∀ a ∈ g.objs, ∀ b ∈ g.objs, a.p.id = b.p.id → a = b

theorem findBf_spec (g : Game) (i : Nat) (o : GO) (h : findBf g i = some o) :
    o ∈ g.objs ∧ o.p.id = i ∧ o.zone = .battlefield := by
  have ho := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [onBf, Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨ho, hp.1, hp.2⟩

/-- 118.10: a permanent sacrificed to pay a cost can't be sacrificed to pay another -/
theorem sac_once (g : Game) (pl i : Nat) (hu : Uniq g) (hf : g.fresh ≠ i)
    (hc : canPay g pl (.sac i) = true) : canPay (doPay g pl (.sac i)) pl (.sac i) = false := by
  simp only [canPay, doPay, inZ] at hc ⊢
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hwc
  unfold sacrifice
  cases hfb : findBf g i with
  | none =>
    exfalso
    unfold findBf at hfb
    have := List.find?_eq_none.mp hfb w hw
    simp [onBf, hwc.1.1, hwc.1.2] at this
  | some o =>
    obtain ⟨ho, hoi, hoz⟩ := findBf_spec g i o hfb
    have hwo : w = o := hu w hw o ho (by rw [hwc.1.1, hoi])
    subst hwo
    have hctl : w.p.ctrl = pl := by
      have := hwc.2; simp [holderOf, hoz] at this; exact this
    simp only [hctl, beq_self_eq_true, ite_true]
    unfold moveBf; rw [hfb]
    simp only [List.any_eq_false, List.mem_append, List.mem_filter, List.mem_singleton]
    intro x hx
    rcases hx with ⟨_, hne⟩ | rfl
    · simp only [bne_iff_ne, ne_eq] at hne; simp [hne]
    · simp [SB.Perm.reborn, SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF, hf]

/-- 118.3: a permanent tapped to pay a cost can't be tapped to pay another -/
theorem tap_once (g : Game) (pl i : Nat) (hu : Uniq g)
    (hc : canPay g pl (.tapP i) = true) (hn : g.costNoTap i = false) : canPay (doPay g pl (.tapP i)) pl (.tapP i) = false := by
  simp only [canPay, doPay] at hc ⊢
  obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hwc
  unfold setTap
  cases hfb : findBf g i with
  | none =>
    exfalso
    unfold findBf at hfb
    have := List.find?_eq_none.mp hfb w hw
    simp [hwc.1.1.1, hwc.1.1.2] at this
  | some o =>
    obtain ⟨ho, hoi, hoz⟩ := findBf_spec g i o hfb
    have hwo : w = o := hu w hw o ho (by rw [hwc.1.1.1, hoi])
    subst hwo
    dsimp only
    rw [if_neg (by simp [hwc.2, hn])]
    have key : ∀ x ∈ (onObj g i (fun x => { x with p := { x.p with tapped := true } })).objs,
        x.p.id = i → onBf x = true → x.p.tapped = true := by
      intro x hx hxi hxb
      simp only [onObj, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      by_cases hy : (y.p.id == i && y.zone == .battlefield) = true
      · simp [hy]
      · simp only [hy, Bool.false_eq_true, ite_false] at hxi hxb ⊢
        exfalso; apply hy; simp only [onBf] at hxb; simp [hxi, beq_iff_eq.mp hxb]
    apply List.any_eq_false.mpr
    intro x hx
    have := key x hx
    cases h1 : x.p.id == i <;> cases h2 : onBf x <;> simp_all

/-- 118.10: the same permanent named twice for two sacrifice costs: the whole payment fails -/
theorem sac_twice_fails (g : Game) (pl i : Nat) (hu : Uniq g) (hf : g.fresh ≠ i) (rest : List CAct) :
    payAll g pl (.sac i :: .sac i :: rest) = none := by
  unfold payAll
  split
  · rename_i hc
    unfold payAll
    rw [sac_once g pl i hu hf hc]; rfl
  · rfl

/-- 118.3: the same permanent named twice for two tap costs: the whole payment fails -/
theorem tap_twice_fails (g : Game) (pl i : Nat) (hu : Uniq g) (hn : g.costNoTap i = false) (rest : List CAct) :
    payAll g pl (.tapP i :: .tapP i :: rest) = none := by
  unfold payAll
  split
  · rename_i hc
    unfold payAll
    rw [tap_once g pl i hu hc hn]; rfl
  · rfl

end CR.CostOnce
