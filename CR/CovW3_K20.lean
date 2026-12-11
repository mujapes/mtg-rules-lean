import CR.PhasingLoop
import CR.TurnBasedLoop
/-!
# W3 K20: phasing on the loop: the untap-step phasing action (502.1), "until" phase-outs not phased in
# by it (610.4a, W3 hub: comingIn reads ext 61), equipment/auras phase in still attached
# (702.26i), redundant instances (702.26p)
-/
namespace CR.CovW3_K20
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (502.1, 702.26a): the untap step's phasing: the permanents that phase in (phased out
directly, controlled by the active player) and those that phase out (phased in, with phasing,
controlled by the active player) are both read from the board before the event, so it all happens at
once (no permanent does both), and the turn-based action uses no stack -/
theorem phasing_tba (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .untap) :
    (phStep p.active s.g).objs = (phaseOut (phaseIn s.g (comingIn s.g p.active)) (goingOut (hasPh s.g) s.g p.active)).objs ∧
    (∀ i ∈ comingIn s.g p.active, i ∉ goingOut (hasPh s.g) s.g p.active) ∧
    (entW0 R X p s).stack = s.stack ∧ (entW0 R X p s).pend = s.pend := by
  refine ⟨rfl, fun i hi => in_out_disjoint (hasPh s.g) s.g p.active i hi, ?_⟩
  exact TurnBasedLoop.tba_no_stack R X p s (by rw [h]; decide)

/-- THEOREM (610.4a): a permanent phased out "until" an event (ext 61 row) does not phase in by the
untap step's turn-based action -/
theorem until_not_in (g : Game) (pl i : Nat) (h : phUntil g i = true) : i ∉ comingIn g pl := by
  simp only [comingIn, List.mem_map, List.mem_filter, not_exists, not_and]
  intro o hm hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
  rw [← hi, hm.2.2] at h; cases h

/-- THEOREM (702.26i, 702.26g): an Aura, Equipment or Fortification phases in with its attachment as it
was (phasing changes no characteristic or status: only the phased-out zone mark); if what it was
attached to is gone, the state-based actions unattach it (704.5m/n) -/
theorem phase_in_keeps_attached (g : Game) (ids : List Nat) (o : GO) (ho : o ∈ (phaseIn g ids).objs) :
    ∃ o0 ∈ g.objs, o.p = o0.p ∧ o.p.attached = o0.p.attached ∧ o.p.attachedPl = o0.p.attachedPl := by
  simp only [phaseIn, List.mem_map] at ho
  obtain ⟨o0, h0, rfl⟩ := ho
  exact ⟨o0, h0, phz_p _ _ _, by rw [phz_p], by rw [phz_p]⟩

/-- THEOREM (702.26p): phasing is one keyword bit (layer 6, read by hasPh): a second instance adds nothing -/
theorem phasing_redundant (n : Nat) : (n ||| 2 ^ phBit) ||| 2 ^ phBit = n ||| 2 ^ phBit := by
  rw [Nat.or_assoc, Nat.or_self]

end CR.CovW3_K20
