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

/-- THEOREM (514.1): in the cleanup step, an active player at or under the maximum hand size discards
nothing: the loop goes on with 514.2 and the hand size is unchanged -/
theorem no_discard (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .cleanup) (m : Nat)
    (hm : R.maxHand s.g p.active = some m) (hs : handSize s.g p.active ≤ m) :
    entW0 R X p s = { s with g := cleanupG s.g } ∧ handSize (entW0 R X p s).g p.active = handSize s.g p.active := by
  have ho : overMax R s.g p.active = false := by
    simp [overMax, hm]; omega
  rw [cleanup_acts R X p s h ho]
  exact ⟨rfl, handSize_cleanup s.g p.active⟩

end CR.CleanupM
