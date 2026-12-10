import CR.GameValidAllP4
/-!
# W0 K05/K27: delayed-trigger creation and "activated this turn" on the machine
-/
namespace CR.CovW0_K05
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (603.7a): a resolving effect creates a delayed triggered ability as one new record whose
birth index is the current length of the event log: only events after its creation can trigger it -/
theorem delay_created (s c k : Nat) (o : DOpt) (p : Event → Bool) (g : Game) :
    ∃ d, ((EffI.delay s c k o p).run g).dnew = g.dnew ++ [d] ∧ d.born = g.evs.length ∧ d.src = s ∧ d.ctrl = c ∧
      ((EffI.delay s c k o p).run g).evs = g.evs := ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- THEOREM (700.10): when an input activates ability k of src (the stack grows), the loop records
src as the source of an ability activated this turn -/
theorem activated_this_turn (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat) (tg)
    (hd : s.cc.c.ps.stepDone = false)
    (hg : s.cc.c.ps.s.stack.length < (fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg)).cc.c.ps.s.stack.length) :
    (src, k) ∈ (fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg)).acts := by
  revert hg
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split
  · intro h; exact absurd h (Nat.lt_irrefl _)
  · intro h; simp only [recAct] at h ⊢; rw [if_pos h]; exact List.mem_cons_self
end CR.CovW0_K05
