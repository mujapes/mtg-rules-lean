import CR.GameValidStackP8
/-!
# W3 K02: combat damage amounts on the loop's damage move (120.2a, 302.4a, 510.1a/c/e)

The damage move (CMove.fight) deals the assignment the player put in only if the WHOLE assignment is
legal (GameValidStackP7.fightAsg, otherwise nothing: 510.1e checks the total assignment, not one
creature's); a legal assignment has every blocker dealing damage assign exactly its power, and every
attacker dealing damage assign exactly its power (unblocked: all to what it attacks; blocked with
blockers left: divided among them / trample), or nothing when it is blocked and no blocker is left.
-/
namespace CR.CovW3_K02c
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (510.1e): the damage actually assigned is the input when the whole assignment is legal,
and nothing at all otherwise -/
theorem all_or_nothing (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) :
    fightAsg g ds atk blk dp asg = asg ∨ fightAsg g ds atk blk dp asg = [] := by
  unfold fightAsg; split
  · exact .inl rfl
  · exact .inr rfl

/-- THEOREM (120.2a, 302.4a, 510.1a, 510.1d): in an assignment the damage move accepts, each blocking
creature dealing damage in this step assigns exactly its power -/
theorem blocker_power (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat))
    (h : (asg.all (fun e => ds.contains e.1 && combatLegal atk blk dp e) && amountsOKC g ds atk blk dp asg) = true)
    (b : Nat × Nat) (hb : b ∈ blk) (hd : ds.contains b.1 = true) :
    fightAsg g ds atk blk dp asg = asg ∧ ((asg.filter (·.1 == b.1)).map (·.2.2)).sum = powerOf g b.1 := by
  refine ⟨by unfold fightAsg; rw [if_pos h], ?_⟩
  simp only [Bool.and_eq_true, amountsOKC, List.all_eq_true] at h
  have := h.2.2 b hb
  simp only [Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h1 | h1
  · rw [hd] at h1; cases h1
  · exact h1

/-- THEOREM (120.2a, 302.4a, 510.1a, 510.1c): in an accepted assignment, an attacking creature dealing
damage in this step assigns exactly its power if it is unblocked (all of it to what it attacks) or
blocked with blockers left, and none if it is blocked with no blocker left -/
theorem attacker_power (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat))
    (h : (asg.all (fun e => ds.contains e.1 && combatLegal atk blk dp e) && amountsOKC g ds atk blk dp asg) = true)
    (a : Nat) (ha : a ∈ atk) (hd : ds.contains a = true) :
    (blkFlag g blk a = false → (assignOfC g blk dp asg a).total = (atkOf g a).power ∧ (assignOfC g blk dp asg a).toPlayer = (atkOf g a).power) ∧
    (blkFlag g blk a = true → (blkListC g blk a).isEmpty = false → (assignOfC g blk dp asg a).total = (atkOf g a).power) ∧
    (blkFlag g blk a = true → (blkListC g blk a).isEmpty = true → (assignOfC g blk dp asg a).total = 0) := by
  simp only [Bool.and_eq_true, amountsOKC, List.all_eq_true] at h
  have hl := h.2.1 a ha
  simp only [hd, Bool.not_true, Bool.false_or] at hl
  unfold CR.legal at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨_, hl⟩ := hl
  refine ⟨fun hb => ?_, fun hb hne => ?_, fun hb he => ?_⟩
  · simp only [hb, Bool.not_false, ite_true, Bool.and_eq_true, beq_iff_eq] at hl; exact hl
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, hne] at hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl; exact hl.1
  · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, he, ite_true, beq_iff_eq] at hl; exact hl

/-- THEOREM (510.1d): in an accepted assignment, damage from a creature that is not attacking (a
blocker) goes only to creatures it is blocking; a blocker that blocks nothing any more assigns none -/
theorem blocker_targets (atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (e : Nat × Tgt × Nat)
    (hl : combatLegal atk blk dp e = true) (hna : atk.contains e.1 = false) :
    ∃ t, e.2.1 = .obj t ∧ blk.contains (e.1, t) = true := by
  obtain ⟨src, tg, n⟩ := e
  cases tg with
  | pl p =>
    simp only at hna
    simp [combatLegal] at hl
    exact absurd (List.contains_iff_mem.mpr hl.1.1) (by rw [hna]; decide)
  | obj t => simp only [combatLegal, hna, Bool.false_and, Bool.false_or, Bool.or_false] at hl; exact ⟨t, rfl, hl⟩

/-- THEOREM (702.19a, 702.19b, 510.1c): in an accepted assignment, a blocked attacker with blockers
left assigns damage beyond its blockers (to what it attacks) only if it has trample, and then only
after assigning lethal damage to each blocker; without trample all of it goes to the blockers -/
theorem trample_only (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat))
    (h : (asg.all (fun e => ds.contains e.1 && combatLegal atk blk dp e) && amountsOKC g ds atk blk dp asg) = true)
    (a : Nat) (ha : a ∈ atk) (hd : ds.contains a = true) (hb : blkFlag g blk a = true) (hne : (blkListC g blk a).isEmpty = false)
    (hp : (assignOfC g blk dp asg a).toPlayer ≠ 0) :
    (atkOf g a).trample = true ∧
      (((assignOfC g blk dp asg a).toBlockers.zip (blkListC g blk a)).all fun (n, b) => decide (n ≥ CR.lethalFor (atkOf g a) b)) = true := by
  simp only [Bool.and_eq_true, amountsOKC, List.all_eq_true] at h
  have hl := h.2.1 a ha
  simp only [hd, Bool.not_true, Bool.false_or] at hl
  unfold CR.legal at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨_, hl⟩ := hl
  simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, hne] at hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl.2 with h0 | h1
  · exact absurd h0 hp
  · exact ⟨h1.1, h1.2⟩

end CR.CovW3_K02c
