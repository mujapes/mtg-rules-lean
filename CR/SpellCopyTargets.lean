import CR.GameValidAllP4
import CR.AbilityCopy

/-! # 707.10c–e: choosing targets for copies of spells -/

namespace CR.SpellCopyTargets
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.AbilityCopy

private def copyWithTargets (s : FC) (source controller : Nat) (chosen : List Tgt) : FC :=
  let old := s.cc.c.ps.s
  let copied := copyWG old source (some controller)
  let copies := copied.spellCopies.map fun (id, origin) =>
    if id == old.g.fresh then (id, { origin with newTargets := some chosen, targetChanges := [] })
    else (id, origin)
  if copied.g.fresh == old.g.fresh then s
  else { s with cc.c.ps.s := { copied with spellCopies := copies } }

/-- Keep the same target count, and validate only changed target positions. -/
def copySpellChoosingTargets (s : FC) (source controller : Nat) (tgt : (Nat × Nat) → List Tgt)
    (chosen : List Tgt) (legal : TargetCheck) (group : GroupCheck) : FC :=
  let key := (source, 0)
  if allowsTargetChanges key (tgtC s tgt key) chosen legal group then copyWithTargets s source controller chosen
  else s

/-- The supplied target must be eligible at every position of the copy. -/
def copySpellTargeting (s : FC) (source controller : Nat) (tgt : (Nat × Nat) → List Tgt)
    (candidate : Tgt) (legal : TargetCheck) (group : GroupCheck) : FC :=
  let key := (source, 0)
  match requiredTargets key (tgtC s tgt key) candidate legal group with
  | none => s
  | some chosen => copyWithTargets s source controller chosen

def copySpellForEachTarget (s : FC) (source controller : Nat) (tgt : (Nat × Nat) → List Tgt)
    (ordered : List Tgt) (legal : TargetCheck) (group : GroupCheck) : FC :=
  ordered.eraseDups.foldl (fun state candidate => copySpellTargeting state source controller tgt candidate legal group) s

/-- Choose one object when a replacement effect has produced several. -/
def chooseCreatedTarget (objects : List Nat) (choice : Option Nat) : Option Tgt :=
  match choice with
  | some id => if objects.contains id then some (.obj id) else none
  | none =>
    match objects.eraseDups with
    | [id] => some (.obj id)
    | _ => none

theorem chosen_created_target (objects : List Nat) (id : Nat) (created : id ∈ objects) :
    chooseCreatedTarget objects (some id) = some (.obj id) := by
  simp [chooseCreatedTarget, created]

theorem unrelated_created_target_refused (objects : List Nat) (id : Nat) (absent : id ∉ objects) :
    chooseCreatedTarget objects (some id) = none := by
  simp [chooseCreatedTarget, absent]

/-- The controller picks a resulting object before checking all target positions. -/
def copyAbilityTargetingCreated (s : WG) (uid controller : Nat) (objects : List Nat) (choice : Option Nat)
    (legal : TargetCheck) (group : GroupCheck) : WG :=
  match chooseCreatedTarget objects choice with
  | some target => copyTargeting s uid controller target legal group
  | none => s

def copySpellTargetingCreated (s : FC) (source controller : Nat) (tgt : (Nat × Nat) → List Tgt)
    (objects : List Nat) (choice : Option Nat) (legal : TargetCheck) (group : GroupCheck) : FC :=
  match chooseCreatedTarget objects choice with
  | some target => copySpellTargeting s source controller tgt target legal group
  | none => s

theorem spell_copy_created_target (s : FC) (source controller : Nat) (tgt : (Nat × Nat) → List Tgt)
    (objects : List Nat) (id : Nat) (legal : TargetCheck) (group : GroupCheck) (created : id ∈ objects) :
    copySpellTargetingCreated s source controller tgt objects (some id) legal group =
      copySpellTargeting s source controller tgt (.obj id) legal group := by
  simp [copySpellTargetingCreated, chosen_created_target objects id created]

theorem chosen_spell_copy_targets (s : FC) (tgt : (Nat × Nat) → List Tgt)
    (source controller : Nat) (card : GO) (chosen : List Tgt) (legal : TargetCheck) (group : GroupCheck)
    (found : s.cc.c.ps.s.g.objs.find? (fun o => o.p.id == source && o.zone == .stack) = some card)
    (allowed : stackRestricted s.cc.c.ps.s.g source 1 = false)
    (fresh : s.chs.lookup s.cc.c.ps.s.g.fresh = none)
    (accepted : allowsTargetChanges (source, 0) (tgtC s tgt (source, 0)) chosen legal group = true) :
    let result := copySpellChoosingTargets s source controller tgt chosen legal group
    result.cc.c.ps.s.stack = (s.cc.c.ps.s.g.fresh, 0) :: s.cc.c.ps.s.stack ∧
      tgtC result tgt (s.cc.c.ps.s.g.fresh, 0) = retgtL (s.cc.c.ps.s.g.ext 52) s.cc.c.ps.s.g.fresh 0 chosen := by
  simp only [copySpellChoosingTargets, accepted, ite_true]
  simp [copyWithTargets, copyWG, allowed, found, tgtC, copySpellCastExt, resolvingDelayTag, evokePaidTag, faceDownSpellCopyTag, fresh]

end CR.SpellCopyTargets
