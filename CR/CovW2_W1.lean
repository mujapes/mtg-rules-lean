import CR.CovW0_K25
/-!
# W2 warm-up (wave-1 rows written for their own situation): "is your Ring-bearer" (701.54e)

The Ring-bearer designation is SB.Desig.ringBearer on the permanent (CovW0_K25.ringE: the Ring tempts pl,
who chooses c). The condition "is your Ring-bearer" reads the board: on the battlefield, under your
control, with the designation. Quantified over every game, player and choice.
-/
namespace CR.CovW2_W1
open CR CR.Gm CR.GameValid

/-- 701.54e: creature x "is pl's Ring-bearer" -/
def isRB (g : Game) (pl x : Nat) : Bool :=
  g.objs.any fun o => o.p.id == x && o.zone == .battlefield && o.p.ctrl == pl && o.p.des.contains .ringBearer

/-- THEOREM (701.54e, with 701.54a): after the Ring tempts pl and pl chooses c, a creature is pl's
Ring-bearer exactly when it is c, on the battlefield under pl's control; a permanent controlled by
another player, or not on the battlefield, is not pl's Ring-bearer whatever its designations -/
theorem is_ring_bearer (pl c x : Nat) (g : Game) :
    isRB ((CovW0_K25.ringE pl c).run g) pl x = true ↔
      x = c ∧ ∃ o ∈ ((CovW0_K25.ringE pl c).run g).objs, o.p.id = c ∧ o.zone = .battlefield ∧ o.p.ctrl = pl := by
  unfold isRB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hi, hz⟩, hc⟩, hd⟩ := h
    have := (CovW0_K25.ring_bearer pl c g o ho hz hc).1 hd
    exact ⟨hi ▸ this, o, ho, this, hz, hc⟩
  · rintro ⟨rfl, o, ho, hi, hz, hc⟩
    have hd := (CovW0_K25.ring_bearer pl x g o ho hz hc).2 hi
    exact ⟨o, ho, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨hi, hz⟩, hc⟩, hd⟩⟩

/-- THEOREM (701.54e): the condition is false for a creature another player controls -/
theorem not_others (g : Game) (pl x : Nat) (h : ∀ o ∈ g.objs, o.p.id = x → o.p.ctrl ≠ pl) : isRB g pl x = false := by
  unfold isRB; rw [List.any_eq_false]; intro o ho hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  exact h o ho hh.1.1.1 hh.1.2

end CR.CovW2_W1
