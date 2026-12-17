import CR.GameMove
/-!
# 723.3c: a prepared permanent is linked to one current exile copy

The link identifies both objects, so a zone change cannot transfer it to
a new card or permanent. The controller is read from the current permanent.
-/
namespace CR.PrepareOne

abbrev Copies := List (Nat × Nat)   -- (permanent, copy)

def create (cs : Copies) (perm cp : Nat) : Copies :=
  (perm, cp) :: cs.filter (fun e => e.1 != perm)

def countFor (cs : Copies) (perm : Nat) : Nat := (cs.filter (fun e => e.1 == perm)).length

theorem at_most_one (cs : Copies) (perm cp : Nat) : countFor (create cs perm cp) perm = 1 := by
  simp [countFor, create, List.filter_filter]

/-- twice phasing in: still one copy -/
theorem twice (perm a b : Nat) : countFor (create (create [] perm a) perm b) perm = 1 :=
  at_most_one _ _ _

open CR CR.Gm

abbrev designation : SB.Desig := CR.Gm.preparedDesignation

abbrev sourceOf (o : GO) : Option Nat := o.prepareSource

def preparedPermanent (g : Game) (source : Nat) : Option GO :=
  (findBf g source).filter (fun o => o.p.des.contains designation)

/-- The cast permission follows control of the prepared permanent. -/
def controllerOf (g : Game) (copy : GO) : Option Nat := do
  let source ← sourceOf copy
  let permanent ← preparedPermanent g source
  some permanent.p.ctrl

def copyObject (g : Game) (source : GO) (inset : SB.Perm) : GO :=
  { zone := .exile
    owner := source.p.ctrl
    copy := true
    preparedLink := some (source.p.id, g.fresh)
    p := { inset.reborn with id := g.fresh, ts := g.fresh, ctrl := source.p.ctrl } }

/-- A prepared permanent gets a copy only while no current copy is in exile. -/
def ensureCopy (profile : Game → GO → Option SB.Perm) (g : Game) (id : Nat) : Game :=
  if g.objs.any (fun o => sourceOf o == some id) then g
  else
    match preparedPermanent g id with
    | none => g
    | some source =>
      match profile g source with
      | none => g
      | some inset => { g with objs := g.objs ++ [copyObject g source inset], fresh := g.fresh + 1 }

theorem preparedPermanent_mem (g : Game) (id : Nat) (source : GO)
    (present : preparedPermanent g id = some source) : source ∈ g.objs := by
  unfold preparedPermanent at present
  cases found : findBf g id with
  | none => simp [found] at present
  | some card =>
    rw [found] at present
    change (if card.p.des.contains designation then some card else none) = some source at present
    split at present
    · cases present
      exact List.mem_of_find?_eq_some found
    · cases present

theorem ensureCopy_cases (profile : Game → GO → Option SB.Perm) (g : Game) (id : Nat) :
    ensureCopy profile g id = g ∨
      ∃ source inset, source ∈ g.objs ∧
        ensureCopy profile g id =
          { g with objs := g.objs ++ [copyObject g source inset], fresh := g.fresh + 1 } := by
  unfold ensureCopy
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · rename_i source present
      split
      · exact .inl rfl
      · exact .inr ⟨source, _, preparedPermanent_mem g id source present, rfl⟩

theorem ensureCopy_mem (profile : Game → GO → Option SB.Perm) (g : Game) (id : Nat)
    (o : GO) (member : o ∈ g.objs) : o ∈ (ensureCopy profile g id).objs := by
  rcases ensureCopy_cases profile g id with same | ⟨_, _, _, same⟩ <;> rw [same]
  · exact member
  · exact List.mem_append_left _ member

theorem ensureCopy_findBf (profile : Game → GO → Option SB.Perm) (g : Game) (id permanent : Nat) :
    findBf (ensureCopy profile g id) permanent = findBf g permanent := by
  rcases ensureCopy_cases profile g id with same | ⟨_, _, _, same⟩ <;> rw [same]
  unfold findBf
  simp [List.find?_append, copyObject, onBf]

theorem sourceOf_copy (g : Game) (source : GO) (inset : SB.Perm) :
    sourceOf (copyObject g source inset) = some source.p.id := by
  simp [sourceOf, GO.prepareSource, copyObject]

theorem ensureCopy_existing (profile : Game → GO → Option SB.Perm) (g : Game) (id : Nat)
    (existsCopy : g.objs.any (fun o => sourceOf o == some id) = true) : ensureCopy profile g id = g := by
  simp [ensureCopy, existsCopy]

theorem ensureCopy_issued (profile : Game → GO → Option SB.Perm) (g : Game) (source : GO) (inset : SB.Perm)
    (missing : g.objs.any (fun o => sourceOf o == some source.p.id) = false)
    (present : preparedPermanent g source.p.id = some source) (printed : profile g source = some inset) :
    (ensureCopy profile g source.p.id).fresh = g.fresh + 1 ∧
      copyObject g source inset ∈ (ensureCopy profile g source.p.id).objs := by
  simp [ensureCopy, missing, present, printed]

theorem controllerOf_new_identity (g : Game) (o : GO) (source original : Nat)
    (link : o.preparedLink = some (source, original)) (changed : o.p.id ≠ original) :
    controllerOf g o = none := by
  simp [controllerOf, sourceOf, GO.prepareSource, link, changed]

#guard
  let body : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 10,
      des := [designation] }
  let source : GO := { zone := .battlefield, p := body }
  let inset := { body with name := 11, des := [] }
  let game : Game := { objs := [source], fresh := 2, pls := [] }
  let issued := ensureCopy (fun _ _ => some inset) game 1
  let repeated := ensureCopy (fun _ _ => some inset) issued 1
  let stillPrepared := Gm.step issued
  let controlChanged := { stillPrepared with objs := stillPrepared.objs.map fun o =>
    if o.p.id == 1 then { o with p.ctrl := 1 } else o }
  let unprepared := { issued with objs := issued.objs.map fun o =>
    if o.p.id == 1 then { o with p.des := [] } else o }
  let phased := { issued with objs := issued.objs.map fun o =>
    if o.p.id == 1 then { o with zone := .phased } else o }
  issued.fresh == 3 && repeated.fresh == 3 &&
    (objById stillPrepared 2).any (fun o => o.p.name == 11 && controllerOf issued o == some 0) &&
    (objById controlChanged 2).any (fun o => controllerOf controlChanged o == some 1) &&
    (objById (Gm.step unprepared) 2).isNone &&
    (objById (Gm.step phased) 2).isNone

end CR.PrepareOne
