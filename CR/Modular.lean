/-!
# 702.43 modular / 702.58 graft: moving +1/+1 counters
* modular N: enters with N; when it dies, you may put a counter on target artifact creature for
  EACH +1/+1 counter it had (LKI count, 603.10a) — new counters, not moved
* graft N: enters with N; whenever another creature enters, you may MOVE one counter from this to it
Counters are conserved by graft; modular creates as many as were lost.
-/
namespace CR.Mod

/-- modular death: counters to put on the target = LKI counters -/
def modular (lki : Nat) (tgt : Nat) : Nat := tgt + lki

/-- graft move (only if it has one) -/
def graft (src dst : Nat) : Nat × Nat := if src = 0 then (src, dst) else (src - 1, dst + 1)

theorem graft_conserves (s d : Nat) : (graft s d).1 + (graft s d).2 = s + d := by
  unfold graft; split <;> omega

theorem graft_empty (d : Nat) : graft 0 d = (0, d) := rfl

/-- repeated grafts can move at most all counters -/
def grafts : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | k+1, p => grafts k (graft p.1 p.2)

theorem grafts_conserve (k : Nat) : ∀ p : Nat × Nat, (grafts k p).1 + (grafts k p).2 = p.1 + p.2 := by
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; simp only [grafts]; rw [ih, graft_conserves]

theorem modular_total (lki t : Nat) : modular lki t - t = lki := by simp [modular]
end CR.Mod
