import CR.GameValidStackP6

/-! # 107.3k: the chosen mana X belongs to an individual activation -/

namespace CR.ActivationX
open CR.Gm CR.GameValid CR.GameValidStack

def withValue (entry : Nat × Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => (resolvingActivationX g entry).getD 0) effect

theorem reads_entry_value (g : Game) (entry : Nat × Nat) (effect : Nat → EffI)
    (value : Nat) (stored : resolvingActivationX g entry = some value) :
    (withValue entry effect).run g = (effect value).run g := by
  simp [withValue, EffI.run, stored]

theorem value_by_entry_id (s : WG) (entry : Nat × Nat) (uid : Nat) (targets : List Tgt)
    (found : recOf s entry = some (uid, targets)) :
    recordedActivationX s entry = s.eActivationX.lookup uid := by
  simp [recordedActivationX, found]

theorem variable_hand_cost (s : WG) (player source slot : Nat) (a : Ab)
    (unmodified : activationManaTerms s.g player source slot = {}) :
    (handActivationCost s player source slot a).generic =
      a.mana.generic + a.xMana * chosenActivationX s player source slot a := by
  unfold handActivationCost
  rw [unmodified]
  rfl

end CR.ActivationX
