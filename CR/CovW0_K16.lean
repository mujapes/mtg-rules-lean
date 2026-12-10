import CR.SettledBoard
/-!
# W0 K16/K04: battle defense SBA on the settled board; 107.2 undetermined numbers read as 0
-/
namespace CR.CovW0_K16
open CR CR.Gm CR.SettledBoard

/-- THEOREM (704.5w): when the state-based actions are done, no non-Siege battle with defense 0 is
left on the battlefield -/
theorem nonsiege_zero_gone (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hn : o.battleNS = true) : o.defense ≠ 0 := by
  intro hd
  have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hd, hn]
  rw [nodies g h o ho] at hx; cases hx

/-- THEOREM (107.2): a number the game can't determine is 0: counters on a permanent that isn't on
the battlefield, and the life total of a seat that doesn't exist, are read as 0 -/
theorem undetermined_zero (g : Game) (t k pl : Nat)
    (ht : ∀ o ∈ g.objs, ¬ (o.p.id = t ∧ o.zone = .battlefield)) (hp : g.pls.length ≤ pl) (hs : shared g = false) :
    ctrsAt g t k = 0 ∧ lifeV g pl = 0 := by
  constructor
  · have : g.objs.find? (fun o => o.p.id == t && o.zone == .battlefield) = none := by
      rw [List.find?_eq_none]; intro o ho; simpa using ht o ho
    simp [ctrsAt, this]
  · simp [lifeV, hs, List.getElem?_eq_none hp]
end CR.CovW0_K16
