import CR.GraveCastLoop
/-!
# 604.5, 604.6, 118.9b for the loop's graveyard permissions (R35)

* 604.6 "Some static abilities apply while a card is in any zone that you could cast or play it from
  ... 'You may [cast/play] [this card] ...'": a card's graveyard permission (Rules.gyc) is used only
  while the card is in its owner's graveyard; anywhere else it does nothing.
* 604.5 "Some static abilities apply while a spell is on the stack" (and 113.6d: an ability that lets a
  player pay an alternative cost "functions on the stack"): the exile-instead half of flashback
  (702.34a) acts only on a spell object leaving the stack; with no such object nothing moves.
* 118.9b "Alternative costs are generally optional. An effect that allows you to cast a spell may
  require a certain alternative cost to be paid": without an alternative cost chosen the spell costs
  its mana cost; a cast through a graveyard permission must use the permission's cost (gy_alt).
-/
namespace CR.GraveCastStatics
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GraveCastLoop

/-- THEOREM (604.6): the permission is used only for a card in its owner's graveyard -/
theorem used_in_graveyard (R : Rules) (g : Game) (pl i : Nat) (h : gyUse R g pl i = true) :
    ∃ o ∈ g.objs, o.p.id = i ∧ o.zone = .graveyard ∧ o.owner = pl := by
  unfold gyUse at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, hs⟩ := h
  unfold gyObj at hs
  split at hs
  · rename_i o hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨o, List.mem_of_find?_eq_some hf, hp.1.1, hp.1.2, hp.2⟩
  · cases hs

/-- THEOREM (604.6): a card that is not in its owner's graveyard is never cast through the permission -/
theorem not_elsewhere (R : Rules) (g : Game) (pl i : Nat)
    (h : ∀ o ∈ g.objs, o.p.id = i → o.owner = pl → o.zone ≠ .graveyard) : gyUse R g pl i = false := by
  cases hu : gyUse R g pl i
  · rfl
  · obtain ⟨o, ho, hi, hz, hw⟩ := used_in_graveyard R g pl i hu
    exact absurd hz (h o ho hi hw)

/-- THEOREM (604.5, 113.6d): the exile-instead replacement only acts on a spell object on the stack: with no
stack object under that id, leaving the stack moves nothing -/
theorem only_on_stack (s : WG) (t : Nat) (z : Zone)
    (h : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = none) :
    (leaveStack s t z).g = s.g := by
  have ha : ReplStack.onSt s.g t = false := by
    unfold ReplStack.onSt; rw [Bool.eq_false_iff]; intro hx
    obtain ⟨o, ho, hq⟩ := List.any_eq_true.1 hx
    exact absurd (List.find?_eq_none.1 h o ho) (by simpa using hq)
  obtain ⟨h1, h2⟩ := ReplStack.out_absent s.g t (exZ s.g t z) ha
  unfold leaveStack lsS lsZ; rw [h1, h2]; simp only [ReplStack.hookG_nil]
  have unmoved : (leaveRaw s t (exZ s.g t z)).g.evs = s.g.evs := by
    unfold leaveRaw moveStackObj
    simp [h]
  rw [ReplStack.finishLeave_no_move _ _ _ _ _ unmoved,
    ReplStack.fin_nil _ _ (by unfold leaveRaw; exact moveStackObj_hooks _ _ _)]
  unfold leaveRaw moveStackObj; simp only; rw [h]

/-- THEOREM (118.9b): with no alternative cost chosen (and no additional cost), the spell costs its mana cost -/
theorem no_alt_mana_cost (R : Rules) (nm : Nat) : costA R nm none [] nm = R.cost nm := by
  simp [costA]

/-- THEOREM (118.9b): an alternative cost is optional outside a graveyard permission: choosing none
passes the permission check whenever the cast does not use the permission -/
theorem alt_optional (R : Rules) (g : Game) (pl i nm : Nat) (hu : gyUse R g pl i = false) :
    gyChoiceOK R g pl i nm none = true := by
  unfold gyChoiceOK; rw [if_neg (by simp [hu])]
  unfold mayhemChoiceOK
  split <;> split <;> rfl

end CR.GraveCastStatics
