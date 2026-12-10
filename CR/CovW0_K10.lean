import CR.GameValidP3
/-!
# W0 K10: zone changes on the machine's movers
-/
namespace CR.CovW0_K10
open CR CR.Gm CR.GameValid

/-- THEOREM (122.2): when a permanent changes zones, the new object (new id, 400.7) has no
counters of any kind: none are carried over -/
theorem counters_not_retained (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    ∃ x, (moveBf g t z).objs.getLast? = some x ∧ x.p.id = g.fresh ∧
      x.p.ctrs = [] ∧ x.p.plus = 0 ∧ x.p.minus = 0 ∧ x.p.capped = 0 := by
  simp only [moveBf, hf, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, by simp [SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF], by simp [SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF],
    by simp [SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF], by simp [SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF],
    by simp [SB.Perm.printed, SB.Perm.setF, SB.Perm.clrF]⟩

end CR.CovW0_K10
