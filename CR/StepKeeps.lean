import CR.Game
/-! # GAPS 301: an SBA round keeps every continuous-effect record (704.3 changes only what SBAs do) -/
namespace CR.StepKeeps
open CR CR.Gm

theorem step_keeps (g : Game) :
    (step g).teffs = g.teffs ∧ (step g).pteffs = g.pteffs ∧ (step g).joinAtk = g.joinAtk ∧
    (step g).out = g.out ∧ (step g).down = g.down ∧ (step g).tord = g.tord ∧ (step g).keep = g.keep := by
  unfold step; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CR.StepKeeps
