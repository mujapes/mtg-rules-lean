import CR.GameBlock
import CR.Evasion
/-!
# Evasion (702 keywords, Evasion.lean) joined to declaring blockers in the flow (509.1b)

The game's block rules = one blocker per attacker (509.1a) AND the evasion restriction, plus
any requirements. Every block the flow accepts obeys every evasion keyword.
-/
namespace CR.Gm
open CR

/-- evasion over (blocker id, attacker id) pairs -/
def evN (I : Ev.Info) (D : List (Nat × Nat)) : Bool :=
  D.all (fun p => Ev.pairOK I p.1 p.2) &&
  D.all fun p => !Ev.has I p.2 Ev.K.menace || decide (2 ≤ (D.filter (·.2 == p.2)).length)

def oneEachN (D : List (Nat × Nat)) : Bool :=
  D.all fun p => (D.filter (·.1 == p.1)).length ≤ 1

def blockRules (I : Ev.Info) (reqs : List (List (Nat × Nat) → Bool)) : Decl.Rules (Nat × Nat) :=
  { restrict := fun D => oneEachN D && evN I D, reqs := reqs }

theorem declared_evasion (I reqs dp) (fb : FB) (B) (h : (declareB (blockRules I reqs) dp fb B).declaredB = true)
    (h0 : fb.declaredB = false) : evN I B = true ∧ (declareB (blockRules I reqs) dp fb B).blocks = B := by
  unfold declareB at *; split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Decl.legal, blockRules] at hc
    rw [if_pos (by simp only [Bool.and_eq_true, Decl.legal, blockRules]; exact hc)]
    exact ⟨hc.2.1.2.2, rfl⟩
  · simp [h0] at h

/-- 702.9b in the flow: a declared block never puts a non-flying, non-reach blocker on a flyer. -/
theorem flow_flying (I reqs dp) (fb : FB) (B) (h : (declareB (blockRules I reqs) dp fb B).declaredB = true)
    (h0 : fb.declaredB = false) (p) (hp : p ∈ B) (hf : Ev.has I p.2 Ev.K.flying = true) :
    Ev.has I p.1 Ev.K.flying = true ∨ Ev.has I p.1 Ev.K.reach = true := by
  have := (declared_evasion I reqs dp fb B h h0).1
  simp only [evN, Bool.and_eq_true] at this
  have := List.all_eq_true.mp this.1 p hp
  simp only [Ev.pairOK, Bool.and_eq_true] at this
  have := this.1.1.1.1.1.1.1.1; simp [hf] at this; simpa using this

/-- 509.1b in the flow: a creature that can't be blocked never appears in a declared block. -/
theorem flow_unblockable (I reqs dp) (fb : FB) (B) (h : (declareB (blockRules I reqs) dp fb B).declaredB = true)
    (h0 : fb.declaredB = false) (p) (hp : p ∈ B) : Ev.has I p.2 Ev.K.unbl = false := by
  have := (declared_evasion I reqs dp fb B h h0).1
  simp only [evN, Bool.and_eq_true] at this
  have := List.all_eq_true.mp this.1 p hp
  simp only [Ev.pairOK, Bool.and_eq_true] at this; simpa using this.1.2

/-- The empty declaration passes the restriction, so declaring no blocks is always open. -/
theorem empty_restrict (I reqs) : (blockRules I reqs).restrict [] = true := by
  simp [blockRules, oneEachN, evN]

end CR.Gm
