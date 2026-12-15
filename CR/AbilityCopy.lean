import CR.GameValidStack

/-! # 707.10: copying an activated or triggered stack entry -/

namespace CR.AbilityCopy
open CR.Gm CR.GameValid CR.GameValidStack

private def transferMetadata {α : Type} (rows : List (Nat × α)) (fresh : Nat) (value : Option α) : List (Nat × α) :=
  (value.toList.map fun data => (fresh, data)) ++ rows.filter (·.1 != fresh)

private theorem transferred_metadata {α : Type} (rows : List (Nat × α)) (fresh : Nat) (value : Option α) :
    (transferMetadata rows fresh value).lookup fresh = value := by
  unfold transferMetadata
  cases value with
  | some value => simp
  | none =>
    simp only [Option.toList_none, List.map_nil, List.nil_append]
    apply List.lookup_eq_none_iff.mpr
    intro row present
    simpa [bne_iff_ne, ne_comm] using (List.mem_filter.mp present).2

/-- Copy a recorded ability to a fresh entry. The source and the announced
targets stay attached to the copy, but its stack controller is the player
under whose control the copy is put on the stack. A copy of a crew entry
still resolves as crew, with no new taps made to pay for the copy. -/
def copyEntry (s : WG) (uid controller : Nat) : WG :=
  let records := syncE s.stack s.etg
  match records.find? (·.1 == uid) with
  | none => s
  | some (_, key, targets) =>
    if !isSpell key && s.stack.contains key && liveP s.g controller then
      let fresh := s.efresh
      { s with
        stack := key :: s.stack
        etg := (fresh, key, targets) :: records
        eControllers := (fresh, controller) :: s.eControllers
        eActivationX := transferMetadata s.eActivationX fresh (s.eActivationX.lookup uid)
        eCrewMembers := transferMetadata s.eCrewMembers fresh ((s.eCrewMembers.lookup uid).map (fun _ => []))
        efresh := fresh + 1 }
    else s

theorem copy_keeps_game (s : WG) (uid controller : Nat) :
    (copyEntry s uid controller).g = s.g := by
  dsimp only [copyEntry]
  split
  · rfl
  · split <;> rfl

theorem copy_keeps_stack_objects (s : WG) (uid controller : Nat) (valid : Valid₆ s) :
    Valid₆ (copyEntry s uid controller) := by
  dsimp only [copyEntry]
  split
  · exact valid
  · split
    · exact fun o present zone => List.mem_cons_of_mem _ (valid o present zone)
    · exact valid

theorem copy_ability_data (s : WG) (uid controller : Nat) (key : Nat × Nat) (targets : List Tgt)
    (found : (syncE s.stack s.etg).find? (·.1 == uid) = some (uid, key, targets))
    (ability : isSpell key = false) (present : key ∈ s.stack) (live : liveP s.g controller = true) :
    let copied := copyEntry s uid controller
    copied.stack = key :: s.stack ∧ recOf copied key = some (s.efresh, targets) ∧
      recordedAbilityController copied key = some controller ∧
      recordedActivationX copied key = s.eActivationX.lookup uid ∧
      recordedCrewMembers copied key = (s.eCrewMembers.lookup uid).map (fun _ => []) := by
  have record : recOf (copyEntry s uid controller) key = some (s.efresh, targets) := by
    simp [copyEntry, found, ability, present, live, recOf]
  refine ⟨by simp [copyEntry, found, ability, present, live], record, ?_, ?_, ?_⟩
  · unfold recordedAbilityController
    rw [record]
    simp [copyEntry, found, ability, present, live]
  · unfold recordedActivationX
    rw [record]
    exact by simpa [copyEntry, found, ability, present, live] using transferred_metadata s.eActivationX s.efresh (s.eActivationX.lookup uid)
  · unfold recordedCrewMembers recordedCrew
    rw [record]
    cases lookup : s.eCrewMembers.lookup uid <;> simp [copyEntry, found, ability, present, live, transferred_metadata, lookup]

end CR.AbilityCopy
