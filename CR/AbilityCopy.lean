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

private def copyUsing (s : WG) (uid controller : Nat)
    (prepare : (Nat × Nat) → List Tgt → Option (List Tgt)) : WG :=
  let records := syncE s.stack s.etg
  let candidate := (records.find? (·.1 == uid)).bind fun (_, key, targets) =>
    (prepare key targets).map fun chosen => (key, chosen)
  match candidate with
  | none => s
  | some (key, targets) =>
    if !isSpell key && s.stack.contains key && liveP s.g controller then
      let fresh := s.efresh
      { s with
        stack := key :: s.stack
        etg := (fresh, key, targets) :: records
        eControllers := (fresh, controller) :: s.eControllers
        eActivationX := transferMetadata s.eActivationX fresh (s.eActivationX.lookup uid)
        eCrewMembers := transferMetadata s.eCrewMembers fresh ((s.eCrewMembers.lookup uid).map (fun _ => []))
        eAbilityCopies := fresh :: s.eAbilityCopies.filter (fun id => records.any (·.1 == id))
        eCopiedCrewReferences := transferMetadata s.eCopiedCrewReferences fresh (crewCostReferences s uid)
        efresh := fresh + 1 }
    else s

/-- Copy a recorded ability to a fresh entry. The source and announced
targets stay attached to it, with a separate controller for the copy. -/
def copyEntry (s : WG) (uid controller : Nat) : WG :=
  copyUsing s uid controller (fun _ targets => some targets)

abbrev TargetCheck := (Nat × Nat) → Nat → Tgt → Bool
abbrev GroupCheck := (Nat × Nat) → List Tgt → Bool

def allowsTargetChanges (key : Nat × Nat) (original targets : List Tgt) (legal : TargetCheck)
    (group : GroupCheck) : Bool :=
  targets == original ||
    (targets.length == original.length && group key targets &&
      ((original.zip targets).zipIdx).all fun ((old, chosen), position) =>
        old == chosen || legal key position chosen)

def requiredTargets (key : Nat × Nat) (original : List Tgt) (target : Tgt) (legal : TargetCheck)
    (group : GroupCheck) : Option (List Tgt) :=
  let targets := List.replicate original.length target
  if !original.isEmpty && group key targets &&
    (List.range original.length).all (fun position => legal key position target) then some targets
  else none

/-- A retained target may now be illegal. Newly chosen targets must
pass their own position's check, and the number of targets stays fixed. -/
def copyChoosingTargets (s : WG) (uid controller : Nat) (targets : List Tgt)
    (legal : TargetCheck) (group : GroupCheck) : WG :=
  copyUsing s uid controller fun key original =>
    if allowsTargetChanges key original targets legal group then some targets else none

/-- To name one target for a copy, it must be legal for each occurrence
of “target” in the chosen ability. -/
def copyTargeting (s : WG) (uid controller : Nat) (target : Tgt)
    (legal : TargetCheck) (group : GroupCheck) : WG :=
  copyUsing s uid controller fun key original => requiredTargets key original target legal group

/-- Each legal candidate gets a separate copy in the supplied order. -/
def copyForEachTarget (s : WG) (uid controller : Nat) (ordered : List Tgt)
    (legal : TargetCheck) (group : GroupCheck) : WG :=
  ordered.eraseDups.foldl (fun state candidate => copyTargeting state uid controller candidate legal group) s

theorem unchanged_copy_targets (s : WG) (uid controller : Nat) (key : Nat × Nat)
    (targets : List Tgt) (legal : TargetCheck) (group : GroupCheck)
    (found : (syncE s.stack s.etg).find? (·.1 == uid) = some (uid, key, targets)) :
    copyChoosingTargets s uid controller targets legal group = copyEntry s uid controller := by
  simp [copyChoosingTargets, copyEntry, copyUsing, allowsTargetChanges, found]

theorem required_target_refused (s : WG) (uid controller : Nat) (key : Nat × Nat)
    (targets : List Tgt) (newTarget : Tgt) (legal : TargetCheck) (group : GroupCheck)
    (found : (syncE s.stack s.etg).find? (·.1 == uid) = some (uid, key, targets))
    (position : Nat) (required : position < targets.length) (illegal : legal key position newTarget = false) :
    copyTargeting s uid controller newTarget legal group = s := by
  have refused : ¬∀ j, j < targets.length → legal key j newTarget = true :=
    fun all => Bool.false_ne_true (illegal ▸ all position required)
  simp [copyTargeting, copyUsing, requiredTargets, found, refused]

theorem copy_keeps_game (s : WG) (uid controller : Nat) :
    (copyEntry s uid controller).g = s.g := by
  dsimp only [copyEntry, copyUsing, Option.bind_map]
  split
  · rfl
  · split <;> rfl

theorem copy_keeps_stack_objects (s : WG) (uid controller : Nat) (valid : Valid₆ s) :
    Valid₆ (copyEntry s uid controller) := by
  dsimp only [copyEntry, copyUsing, Option.bind_map]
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
    simp [copyEntry, copyUsing, found, ability, present, live, recOf]
  refine ⟨by simp [copyEntry, copyUsing, found, ability, present, live], record, ?_, ?_, ?_⟩
  · unfold recordedAbilityController
    rw [record]
    simp [copyEntry, copyUsing, found, ability, present, live]
  · unfold recordedActivationX
    rw [record]
    exact by simpa [copyEntry, copyUsing, found, ability, present, live] using transferred_metadata s.eActivationX s.efresh (s.eActivationX.lookup uid)
  · unfold recordedCrewMembers recordedCrew
    rw [record]
    cases lookup : s.eCrewMembers.lookup uid <;> simp [copyEntry, copyUsing, found, ability, present, live, transferred_metadata, lookup]

theorem copy_marks_its_new_entry (s : WG) (uid controller : Nat) (key : Nat × Nat)
    (targets : List Tgt)
    (found : (syncE s.stack s.etg).find? (·.1 == uid) = some (uid, key, targets))
    (ability : isSpell key = false) (present : key ∈ s.stack) (live : liveP s.g controller = true) :
    s.efresh ∈ (copyEntry s uid controller).eAbilityCopies := by
  simp [copyEntry, copyUsing, found, ability, present, live]

theorem copy_preserves_crew_cost_references (s : WG) (uid controller : Nat)
    (key : Nat × Nat) (targets : List Tgt)
    (found : (syncE s.stack s.etg).find? (·.1 == uid) = some (uid, key, targets))
    (ability : isSpell key = false) (present : key ∈ s.stack) (live : liveP s.g controller = true) :
    recordedCrewReferences (copyEntry s uid controller) key = crewCostReferences s uid := by
  have record := (copy_ability_data s uid controller key targets found ability present live).2.1
  have inherited : (copyEntry s uid controller).eCopiedCrewReferences.lookup s.efresh =
      crewCostReferences s uid := by
    simpa [copyEntry, copyUsing, found, ability, present, live] using
      transferred_metadata s.eCopiedCrewReferences s.efresh (crewCostReferences s uid)
  have paid : (copyEntry s uid controller).eCrewMembers.lookup s.efresh =
      (s.eCrewMembers.lookup uid).map (fun _ => []) := by
    simpa [copyEntry, copyUsing, found, ability, present, live] using
      transferred_metadata s.eCrewMembers s.efresh ((s.eCrewMembers.lookup uid).map (fun _ => []))
  unfold recordedCrewReferences
  rw [record]
  change ((copyEntry s uid controller).eCopiedCrewReferences.lookup s.efresh).or
    ((copyEntry s uid controller).eCrewMembers.lookup s.efresh) = crewCostReferences s uid
  rw [inherited, paid]
  cases previous : s.eCopiedCrewReferences.lookup uid <;>
    cases original : s.eCrewMembers.lookup uid <;> simp [crewCostReferences, previous, original]

theorem copied_crew_effect_reuses_original_payment :
    let player : CR.SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let ability := (4, 1)
    let original : WG :=
      { g := { objs := [], pls := [player], fresh := 8 }
        stack := [ability], etg := [(2, ability, [])], efresh := 3, eCrewMembers := [(2, [7])] }
    let once := copyEntry original 2 0
    let twice := copyEntry once 3 0
    recordedCrewReferences twice ability = some [7] ∧
      recordedCrewMembers twice ability = some [] := by
  decide

end CR.AbilityCopy
