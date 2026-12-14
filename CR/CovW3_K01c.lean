import CR.CovW3_K01b
/-!
# W3 K01/K02: nothing happens between steps (500.12); only creatures attack and block (302.5)
-/
namespace CR.CovW3_K01c
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (500.12, 500.11): passing from one step to the next logs no event of its own: a skipped
step logs nothing; an entered step logs only a pending skip-then-act action (614.10b, thenW), its turn-based action (entW0) and then its
begin event -/
theorem between_steps (R : Rules) (X : RCtx) (a : Bool) (fs : FS) :
    (skipsAt R a fs = true → (advStepX R X a fs).ps.s.g.evs = fs.ps.s.g.evs) ∧
    (skipsAt R a fs = false → (advStepX R X a fs).ps.s.g.evs =
      (entW0 R X (pnext R a fs) (thenW R X (pnext R a fs) (thenSrc (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g) { (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs) with g := ReplGame.clrSk (withXqT (pnextQ R a fs).2 R.table.n (pnext R a fs) fs).g })).g.evs ++
        [Event.begin (stepCode (pnext R a fs).step) (pnext R a fs).active]) := by
  refine ⟨fun h => by simp [advStepX, h, withXqT, ReplGame.skipWb], fun h => ?_⟩
  rw [(CovW3_K01b.advance_enters R X a fs h).1]
  rfl

/-- THEOREM (302.5, 508.1a, 509.1a): only creatures attack and block: every attacker the attack
declaration takes is an untapped creature on the battlefield its controller controls (eligible), and
every declared block pairs an eligible blocker of the defending player with an attacker -/
theorem attackers_are_creatures (ap : Nat) (as : List Nat) (g : Game) (a : Nat) (h : a ∈ attackersOK ap as g) :
    ∃ o ∈ g.objs, o.p.id = a ∧ onBf o = true ∧ o.p.isCreature = true ∧ seatAllowed g ap o.p.ctrl = true := by
  unfold attackersOK at h
  obtain ⟨_, he⟩ := List.mem_filter.mp h
  have he := List.contains_iff_mem.mp he
  unfold eligible at he
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
  obtain ⟨hm, hc⟩ := List.mem_filter.mp ho
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  exact ⟨o, hm, rfl, hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2⟩

/-- THEOREM (302.5, 509.1a): every pair the block declaration may take has an untapped creature of the
defending player on the battlefield as its blocker -/
theorem blockers_are_creatures (g : Game) (dp : Nat) (atk : List Nat) (b : Nat × Nat) (h : b ∈ eligibleB g dp atk) :
    ∃ o ∈ g.objs, o.p.id = b.1 ∧ onBf o = true ∧ o.p.isCreature = true ∧ seatAllowed g dp o.p.ctrl = true ∧ b.2 ∈ atk := by
  unfold eligibleB at h
  obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  unfold blockersOf at hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hm, hc⟩ := List.mem_filter.mp ho
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  exact ⟨o, hm, rfl, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, ha⟩

end CR.CovW3_K01c
