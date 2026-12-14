import CR.TurnBasedLoop
/-!
# R112: 514.1 on the machine's cleanup step (a LEAF)

The loop's turn-based actions on entering a step (`TurnBasedLoop`'s `entW0`): in the cleanup step a
player over the maximum hand size (`GameValidAll.overMax`) discards first (the loop waits); one at or
under it discards nothing: the step goes straight on to 514.2 and the hand is unchanged.
-/
namespace CR.CleanupM
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TurnBasedLoop

theorem handSize_cleanup (g : Game) (pl : Nat) : handSize (cleanupG g) pl = handSize g pl := by
  unfold handSize cleanupG
  simp only [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro o _
  simp only [Function.comp]
  unfold clearGO
  split
  · rename_i hb
    simp [isZ, onBf] at hb ⊢
    simp [hb, holderOf]
  · rfl

/-- 514.1: when everyone taking the turn meets their hand limit, no card
is discarded and the machine goes straight to 514.2. -/
theorem no_discard (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (pl : Nat)
    (h : p.step = .cleanup) (ho : turnOverMax R s.g p.active = false) :
    entW0 R X p s = { s with g := cleanupG s.g } ∧
      handSize (entW0 R X p s).g pl = handSize s.g pl := by
  rw [cleanup_acts R X p s h ho]
  exact ⟨rfl, handSize_cleanup s.g pl⟩

end CR.CleanupM
