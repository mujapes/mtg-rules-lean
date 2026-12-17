import CR.TransformLoop
import CR.CovW1b_K14
import CR.GameValidAllP5
/-!
# Transform and convert on the game loop

An individual transform changes its face and timestamp as the instruction
resolves. The batch application is also used for simultaneous day/night
changes. Both use the printed characteristics supplied by card data.
-/
namespace CR.TransformFace
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TransformLoop

/-- the name of object i (card data is keyed by name) -/
def nameOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? (·.p.id == i)).map (·.p.name)

/-- the face up after turning i over: card data `face nm back?` -/
def upFace (face : Nat → Bool → Option FaceC) (g : Game) (i : Nat) : Option FaceC :=
  match nameOf g i with
  | some nm => face nm (backUp g i)
  | none => none

private def tfRequest (face : Nat → Bool → Option FaceC) (i : Nat) (g : Game) : Game :=
  let turned := turnOverG true g i
  { turned with tfq := [(i, upFace face turned i)] }

def tfG (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (i : Nat) (g : Game)
    (converted : Bool := false) : Game :=
  if canTurnOver can g i converted then
    { tfApply (tfRequest face i g) with
      tfq := g.tfq.filter (·.1 != i)
      evs := if (findBf g i).isSome then g.evs ++ [faceTurnEvent i converted] else g.evs }
  else g

private def tfH (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC)
    (i : Nat) (converted : Bool) (g : Game) (o : GO) : GO :=
  if canTurnOver can g i converted then tfO (tfRequest face i g) o else o

private theorem tfH_kept (can face i converted g) : Kept (tfH can face i converted g) := by
  intro o
  unfold tfH
  split
  · exact ⟨(tfO_pure _ o).1, (tfO_pure _ o).2.1, (tfO_pure _ o).2.2,
      (tfO_keep _ o).1, (tfO_keep _ o).2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem tfRequest_fresh (face i g) : (tfRequest face i g).fresh = g.fresh := by
  simp [tfRequest]

theorem tfG_book (can face i) (converted : Bool := false) :
    BookOnly (fun g => { tfG can face i g converted with objs := g.objs }) := by
  intro g
  by_cases allowed : canTurnOver can g i converted = true
  · have clock := tfApply_fresh_le (tfRequest face i g)
    rw [tfRequest_fresh] at clock
    have old := turnOverG_book (fun _ _ => true) i g
    simp only [tfG, allowed, ite_true]
    exact ⟨True.intro, clock, old.2.2.1, old.2.2.2.1, old.2.2.2.2⟩
  · simp [tfG, allowed]

/-- 701.27a/701.28a + 712.8/613.7g: apply the new face immediately, so
a second instruction sees the characteristics and timestamp of the first. -/
def transformF (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (i : Nat)
    (converted : Bool := false) : EffI :=
  .gen (tfH can face i converted) (fun g => { tfG can face i g converted with objs := g.objs })
    (tfH_kept can face i converted) (tfG_book can face i converted)

theorem tfF_run (can face i g) (converted : Bool := false) :
    (transformF can face i converted).run g = tfG can face i g converted := by
  simp only [transformF, EffI.run, genRun]
  by_cases allowed : canTurnOver can g i converted = true
  · have action : tfH can face i converted g = tfO (tfRequest face i g) := by
      funext o
      simp [tfH, allowed]
    have requestObjs : (tfRequest face i g).objs = g.objs :=
      (turnOverG_book (fun _ _ => true) i g).1
    simp only [tfG, allowed, ite_true, action, tfApply, requestObjs]
  · have action : tfH can face i converted g = id := by
      funext o
      simp [tfH, allowed]
    simp [tfG, allowed, action]

theorem tfF_tback (can face i) (g : Game) :
    ((transformF can face i).run g).tback = (turnOverG (canTurnOver can g i) g i).tback := by
  rw [tfF_run]
  unfold tfG
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; simp [turnOverG, h]

theorem tfF_consumed (can face i) (g : Game) (h : can g i = true) (hu : faceTurnPermitted g i = true)
    (bound : dayNightTransformLocked g i = false) :
    ((transformF can face i).run g).tfq = g.tfq.filter (·.1 != i) := by
  simp [tfF_run, tfG, canTurnOver, h, hu, bound]

theorem tfF_cant (can face i) (g : Game) (h : can g i = false) (converted : Bool := false) :
    (transformF can face i converted).run g = g := by
  simp [tfF_run, tfG, canTurnOver, h]

theorem tfF_face_down (can face i) (g : Game) (hd : downNow g i = true) :
    (transformF can face i).run g = g := by
  simp [tfF_run, tfG, canTurnOver, faceTurnPermitted, hd]

/-- THEOREM (701.27c): the loop's application keeps every object, id and zone -/
theorem tfApply_objs_ids (g : Game) :
    (tfApply g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  simp only [tfApply, List.map_map]; apply List.map_congr_left; intro o _
  simp [Function.comp, (tfO_pure g o).1, (tfO_pure g o).2.1]

theorem tfF_ids (can face i) (g : Game) (converted : Bool := false) :
    ((transformF can face i converted).run g).objs.map (fun o => (o.p.id, o.zone)) =
      g.objs.map (fun o => (o.p.id, o.zone)) :=
  genRun_idz _ _ (tfH_kept can face i converted) g

theorem tfF_down (can face i) (g : Game) (converted : Bool := false) :
    ((transformF can face i converted).run g).down = g.down := by
  rw [tfF_run can face i g converted]
  unfold tfG
  split
  · unfold tfApply tfRequest turnOverG
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> rfl
  · rfl

/-- 701.28b: a conversion emits its own event and does not turn the card face up or down. -/
theorem tfF_event (can face i) (g : Game) (converted : Bool)
    (allowed : canTurnOver can g i converted = true) (battlefield : (findBf g i).isSome = true) :
    ((transformF can face i converted).run g).evs = g.evs ++ [faceTurnEvent i converted] := by
  simp [tfF_run, tfG, allowed, battlefield]

def convertF (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (i : Nat) : EffI :=
  transformF (fun g id => (findBf g id).isSome && can g id) face i true

/-- 701.28g: the same prohibition blocks both face-turn actions. -/
theorem faceTurn_prohibited (can face id) (g : Game) (blocked : faceTurnForbidden g id = true) :
    (transformF can face id).run g = g ∧ (convertF can face id).run g = g := by
  simp [convertF, tfF_run, tfG, canTurnOver, faceTurnPermitted, blocked]

/-- 713.1c: a card marked as a meld card ignores both turn instructions. -/
theorem meldFaceTurn_ignored (can face id) (g : Game) (meld : isMeldObject g id = true) :
    (transformF can face id).run g = g ∧ (convertF can face id).run g = g := by
  simp [convertF, tfF_run, tfG, canTurnOver, faceTurnPermitted, meld]

theorem convert_event (can face i) (g : Game) (allowed : can g i = true)
    (battlefield : (findBf g i).isSome = true) (up : faceTurnPermitted g i = true) :
    ((convertF can face i).run g).evs = g.evs ++ [faceTurnEvent i true] ∧
      ((convertF can face i).run g).down = g.down := by
  exact ⟨tfF_event _ _ _ _ _ (by simp [canTurnOver, battlefield, allowed, up]) battlefield,
    tfF_down _ _ _ _ true⟩

private def mergedTurnMembers (g : Game) (id : Nat) : List GO :=
  g.objs.filter (fun o => (o.p.id == id && onBf o) || (o.partOf == some id && o.zone == .phased))

private def nextMergedFace (g : Game) (o : GO) : Option SB.Perm := do
  if o.lay != Lay.tdfc || downNow g o.p.id then none else
    let face ← if backUp g o.p.id then o.nrm else o.alt[0]?
    if face.nonperm then none else some face

/-- 731.2i: each eligible transforming component turns, using its
own other face, while the merged permanent keeps its identity. -/
def mergedTurnPlan (g : Game) (id : Nat) (converted : Bool) : List (Nat × SB.Perm) :=
  let members := mergedTurnMembers g id
  if !(findBf g id).isSome || members.length < 2 || !faceTurnPermitted g id ||
      (!converted && dayNightTransformLocked g id) then []
  else members.filterMap fun o => (nextMergedFace g o).map (fun face => (o.p.id, face))

private def mergedTurnObject (id : Nat) (converted : Bool) (g : Game) (o : GO) : GO :=
  let plan := mergedTurnPlan g id converted
  if plan.isEmpty then o
  else if o.p.id == id && onBf o then
    let top := (CovW1b_K14.mergeTopComponent g id).map (·.p.id) |>.getD id
    let original := (plan.lookup id).or o.cvo
    let visible := ((plan.lookup top).map (fun face => wear face o.p)).getD o.p
    let keywords := (mergedTurnMembers g id).foldl (fun bits component =>
      let current := if component.p.id == id then o.cvo.getD o.p else component.p
      let face := (plan.lookup component.p.id).getD current
      if downNow g component.p.id then bits else bits ||| face.kw) 0
    { o with
      cvo := original
      p := { visible with ts := g.fresh, kw := kwWear keywords o.p.kw } }
  else if let some face := plan.lookup o.p.id then { o with p := wear face o.p }
  else o

private theorem mergedTurnObject_kept (id : Nat) (converted : Bool) (g : Game) :
    Kept (mergedTurnObject id converted g) := by
  intro o
  unfold mergedTurnObject
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · cases selected : (mergedTurnPlan g id converted).lookup
          (((CovW1b_K14.mergeTopComponent g id).map (·.p.id)).getD id) <;> simp [selected, wear]
    · split
      · simp [wear]
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def mergedTurnBook (id : Nat) (converted : Bool) (g : Game) : Game :=
  let plan := mergedTurnPlan g id converted
  if plan.isEmpty then g else
    let retained := g.tback.filter (fun (old, _) => (plan.lookup old).isNone)
    let backs := plan.filterMap (fun (component, _) =>
      if backUp g component then none else some (component, 1))
    StickerClock.renew { g with
      tback := retained ++ backs
      fresh := g.fresh + 1
      evs := g.evs ++ [faceTurnEvent id converted] } id

private theorem mergedTurnBook_only (id : Nat) (converted : Bool) : BookOnly (mergedTurnBook id converted) := by
  intro g
  unfold mergedTurnBook
  dsimp only
  split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    simp [StickerClock.renew]
    omega

def transformMergedF (id : Nat) (converted : Bool := false) : EffI :=
  .gen (mergedTurnObject id converted) (mergedTurnBook id converted)
    (mergedTurnObject_kept id converted) (mergedTurnBook_only id converted)

theorem transform_merged_no_change (g : Game) (id : Nat) (converted : Bool)
    (nothing : mergedTurnPlan g id converted = []) : (transformMergedF id converted).run g = g := by
  have keep : mergedTurnObject id converted g = (fun o => o) := by
    funext o
    simp [mergedTurnObject, nothing]
  simp [transformMergedF, EffI.run, genRun, mergedTurnBook, nothing, keep, List.map_id_fun]

def hasTransformComponents (g : Game) (id : Nat) : Bool :=
  2 ≤ (mergedTurnMembers g id).length

def transformWithComponents (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC)
    (id : Nat) (converted : Bool := false) : EffI :=
  .look (fun g => if hasTransformComponents g id then 1 else 0) fun merged =>
    if merged = 1 then transformMergedF id converted else transformF can face id converted

theorem transformWithComponents_single (can face) (g : Game) (id : Nat) (converted : Bool)
    (single : hasTransformComponents g id = false) :
    (transformWithComponents can face id converted).run g =
      (transformF can face id converted).run g := by
  simp [transformWithComponents, EffI.run, single]

theorem transformWithComponents_merged (can face) (g : Game) (id : Nat) (converted : Bool)
    (merged : hasTransformComponents g id = true) :
    (transformWithComponents can face id converted).run g =
      (transformMergedF id converted).run g := by
  simp [transformWithComponents, EffI.run, merged]

theorem transformWithComponents_ids (can face) (g : Game) (id : Nat) (converted : Bool) :
    ((transformWithComponents can face id converted).run g).objs.map
        (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
  cases merged : hasTransformComponents g id
  · rw [transformWithComponents_single can face g id converted merged]
    exact tfF_ids can face id g converted
  · rw [transformWithComponents_merged can face g id converted merged]
    simp only [transformMergedF, EffI.run, genRun, List.map_map]
    congr 1
    funext o
    obtain ⟨identity, zone, _, _, _⟩ := mergedTurnObject_kept id converted g o
    simp [identity, zone]

private theorem transformWithComponents_links (can face) (g : Game) (id : Nat)
    (converted : Bool) : ((transformWithComponents can face id converted).run g).links = g.links := by
  cases merged : hasTransformComponents g id
  · rw [transformWithComponents_single can face g id converted merged, tfF_run can face id g converted]
    unfold tfG
    split
    · unfold tfRequest tfApply turnOverG
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      split <;> rfl
    · rfl
  · rw [transformWithComponents_merged can face g id converted merged]
    simp [transformMergedF, EffI.run, genRun, mergedTurnBook, StickerClock.renew]
    split <;> rfl

theorem transformWithComponents_down (can face) (g : Game) (id : Nat) (converted : Bool) :
    ((transformWithComponents can face id converted).run g).down = g.down := by
  cases merged : hasTransformComponents g id
  · rw [transformWithComponents_single can face g id converted merged]
    exact tfF_down can face id g converted
  · rw [transformWithComponents_merged can face g id converted merged]
    simp [transformMergedF, EffI.run, genRun, mergedTurnBook, StickerClock.renew]
    split <;> rfl

/-- A printed face is eligible only on this object's own transforming
card or token. Copy effects may change the displayed characteristics. -/
def physicalTurnAllowed (g : Game) (id : Nat) : Bool :=
  !(g.out.any (·.1 == id)) &&
    (findBf g id).any (fun o => (nextMergedFace g o).isSome)

private def physicalSingleFace (g : Game) (id : Nat) (converted : Bool) : Option SB.Perm :=
  if canTurnOver physicalTurnAllowed g id converted then
    (findBf g id).bind (nextMergedFace g)
  else none

private def physicalSingleObject (id : Nat) (converted : Bool) (g : Game) (o : GO) : GO :=
  if o.p.id == id && onBf o then
    match physicalSingleFace g id converted with
    | some face => wearPrintedFace g.fresh face o
    | none => o
  else o

private theorem physicalSingleObject_kept (id : Nat) (converted : Bool) (g : Game) :
    Kept (physicalSingleObject id converted g) := by
  intro o
  unfold physicalSingleObject
  split
  · split
    · exact wearPrintedFace_kept _ _ o
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def physicalSingleBook (id : Nat) (converted : Bool) (g : Game) : Game :=
  if (physicalSingleFace g id converted).isSome then
    StickerClock.renew { turnOverG true g id with
      evs := g.evs ++ [faceTurnEvent id converted], fresh := g.fresh + 1 } id
  else g

private theorem physicalSingleBook_only (id : Nat) (converted : Bool) :
    BookOnly (physicalSingleBook id converted) := by
  intro g
  unfold physicalSingleBook
  split
  · have frame := turnOverG_book (fun _ _ => true) id g
    refine ⟨frame.1, ?_, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2⟩
    simp [StickerClock.renew]
    omega
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

private def transformPhysicalSingle (id : Nat) (converted : Bool) : EffI :=
  .gen (physicalSingleObject id converted) (physicalSingleBook id converted)
    (physicalSingleObject_kept id converted) (physicalSingleBook_only id converted)

private theorem transformPhysicalSingle_no_change (id : Nat) (converted : Bool) (g : Game)
    (noFace : physicalSingleFace g id converted = none) :
    (transformPhysicalSingle id converted).run g = g := by
  have unmoved : physicalSingleObject id converted g = (fun o => o) := by
    funext o
    simp [physicalSingleObject, noFace]
  simp [transformPhysicalSingle, EffI.run, genRun, physicalSingleBook, noFace, unmoved, List.map_id_fun]

/-- A transform or convert instruction which checks the permanent's
physical profile as well as the effect's supplied restrictions. -/
def physicalFaceTurn (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC)
    (id : Nat) (converted : Bool := false) : EffI :=
  .look (fun g => if can g id && !(g.out.any (·.1 == id)) then 1 else 0) fun allowed =>
    if allowed = 1 then
      .look (fun g => if hasTransformComponents g id then 1 else 0) fun merged =>
        if merged = 1 then transformWithComponents physicalTurnAllowed face id converted
        else transformPhysicalSingle id converted
    else .prims 0 []

/-- 607.1b: turning a double-faced permanent keeps its printed links
available under the same identity, regardless of the resulting face. -/
theorem physicalFaceTurn_printedLinks (can face) (g : Game) (id slot : Nat)
    (converted : Bool) :
    Linked.refs ((physicalFaceTurn can face id converted).run g).links id (.printed slot) =
      Linked.refs g.links id (.printed slot) := by
  have same : ((physicalFaceTurn can face id converted).run g).links = g.links := by
    by_cases allowed : (can g id && !(g.out.any (·.1 == id))) = true
    · cases merged : hasTransformComponents g id
      · simp only [physicalFaceTurn, allowed, ite_true, EffI.run, merged, Bool.false_eq_true,
          ite_false, Nat.reduceEqDiff, transformPhysicalSingle, genRun]
        unfold physicalSingleBook
        split
        · unfold StickerClock.renew turnOverG
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          split <;> rfl
        · rfl
      · simpa [physicalFaceTurn, allowed, EffI.run, merged] using
          transformWithComponents_links physicalTurnAllowed face g id converted
    · simp [physicalFaceTurn, allowed, EffI.run, runPrims]
  rw [same]

/-- 712.7: an ordinary card copying a double-faced card cannot turn over.
The same restriction applies when the instruction says convert. -/
theorem physicalFaceTurn_single_ineligible (can face) (g : Game) (id : Nat)
    (converted : Bool) (single : hasTransformComponents g id = false)
    (ineligible : physicalTurnAllowed g id = false) :
    (physicalFaceTurn can face id converted).run g = g := by
  by_cases allowed : (can g id && !(g.out.any (·.1 == id))) = true
  · simp only [physicalFaceTurn, allowed, ite_true, EffI.run, single, Bool.false_eq_true,
      ite_false, Nat.reduceEqDiff]
    exact transformPhysicalSingle_no_change _ _ _ (by
      simp [physicalSingleFace, canTurnOver, ineligible])
  · simp [physicalFaceTurn, allowed, EffI.run, runPrims]

/-- 712.6c/d: a physical turn presents the complete next printed
face of a single permanent that has no copy effect stored on it. -/
theorem physicalFaceTurn_printed (can face) (g : Game) (id : Nat) (converted : Bool)
    (o : GO) (next : SB.Perm)
    (permitted : (can g id && !(g.out.any (·.1 == id))) = true)
    (single : hasTransformComponents g id = false)
    (found : findBf g id = some o)
    (mayTurn : canTurnOver physicalTurnAllowed g id converted = true)
    (faceProfile : nextMergedFace g o = some next) (original : o.cvo = none) :
    { o with p := { wear next o.p with ts := g.fresh } } ∈
      ((physicalFaceTurn can face id converted).run g).objs := by
  have inGame := List.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at inGame
  have member := List.mem_of_find?_eq_some found
  have profile : physicalSingleFace g id converted = some next := by
    simp [physicalSingleFace, mayTurn, found, faceProfile]
  simp only [physicalFaceTurn, permitted, ite_true, EffI.run, single, Bool.false_eq_true,
    ite_false, Nat.reduceEqDiff, transformPhysicalSingle, genRun]
  apply List.mem_map.mpr
  exact ⟨o, member, by simp [physicalSingleObject, inGame.1, inGame.2, profile, wearPrintedFace, original]⟩

theorem physicalFaceTurn_single_layout (can face) (g : Game) (id : Nat) (converted : Bool)
    (single : hasTransformComponents g id = false) (o : GO) (found : findBf g id = some o)
    (ordinary : o.lay ≠ Lay.tdfc) : (physicalFaceTurn can face id converted).run g = g := by
  apply physicalFaceTurn_single_ineligible can face g id converted single
  simp [physicalTurnAllowed, found, nextMergedFace, ordinary]

/-- The back face of a physical card can be put onto the battlefield
when it is a permanent face. Resolving spells use the stack-entry path. -/
def backFaceForEntry (g : Game) (card : Nat) : Option SB.Perm := do
  let o ← objById g card
  if (o.lay == Lay.tdfc || o.lay == Lay.mdfc) && o.nrm.isSome && !o.token && !o.copy &&
      o.zone != .stack && o.zone != .battlefield && o.zone != .phased && o.zone != .outside then
    o.alt.head?.filter (fun face => !face.nonperm)
  else none

private def presentBackForEntry (card : Nat) (face : SB.Perm) (_ : Game) (o : GO) : GO :=
  if o.p.id == card then { o with p := wear face o.p } else o

private theorem presentBackForEntry_kept (card : Nat) (face : SB.Perm) (g : Game) :
    Kept (presentBackForEntry card face g) := by
  intro o
  unfold presentBackForEntry
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def entryDestination (start card entrant : Nat) (g : Game) : Option Zone :=
  (g.evs.drop start).findSome? fun
    | .zone old new _ destination =>
      if old == card && new == entrant then some destination else none
    | _ => none

private def restoreAfterBackEntry (start card entrant : Nat) (original : SB.Perm) (g : Game) (o : GO) : GO :=
  if o.p.id == card then { o with p := wear original o.p }
  else if o.p.id == entrant && (entryDestination start card entrant g).any (· != .battlefield) then
    { o with p := nrmP o o.p }
  else o

private theorem restoreAfterBackEntry_kept (start card entrant : Nat) (original : SB.Perm) (g : Game) :
    Kept (restoreAfterBackEntry start card entrant original g) := by
  intro o
  unfold restoreAfterBackEntry
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · unfold nrmP
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def recordBackEntry (start card entrant : Nat) (g : Game) : Game :=
  if entryDestination start card entrant g == some .battlefield && (findBf g entrant).isSome &&
      !downNow g entrant && !backUp g entrant then
    { g with tback := (entrant, 0) :: g.tback }
  else g

private theorem recordBackEntry_only (start card entrant : Nat) :
    BookOnly (recordBackEntry start card entrant) := by
  intro g
  unfold recordBackEntry
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 712.11a/b: put a nonstack card onto the battlefield with its
back face up. An invalid face stays put. The ordinary movement step
still checks replacement effects before the back face is recorded. -/
def putCardBackUp (card : Nat) : EffI :=
  .lookToken (fun g => backFaceForEntry g card) fun profile =>
    match profile with
    | none => .prims 0 []
    | some face =>
      .lookToken (fun g => (objById g card).map (·.p)) fun saved =>
        match saved with
        | none => .prims 0 []
        | some original =>
          .look (·.evs.length) fun start =>
            .bind (.seq
              (.gen (presentBackForEntry card face) id (presentBackForEntry_kept card face)
                (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
              (.move card .battlefield)) fun entrant =>
                .gen (restoreAfterBackEntry start card entrant original) (recordBackEntry start card entrant)
                  (restoreAfterBackEntry_kept start card entrant original)
                  (recordBackEntry_only start card entrant)

/-- A card with no eligible back face stays where it is. -/
theorem putCardBackUp_ineligible (g : Game) (card : Nat)
    (unavailable : backFaceForEntry g card = none) : (putCardBackUp card).run g = g := by
  simp [putCardBackUp, unavailable, EffI.run, runPrims]

/-- If the selected back is an instant or sorcery, a nonstack card stays put. -/
theorem putCardBackUp_nonpermanent (g : Game) (card : Nat) (o : GO) (face : SB.Perm)
    (found : objById g card = some o) (proposed : o.alt.head? = some face)
    (nonpermanent : face.nonperm = true) : (putCardBackUp card).run g = g := by
  apply putCardBackUp_ineligible
  simp only [backFaceForEntry, found, bind, Option.bind]
  split <;> simp [proposed, nonpermanent]

/-- When an attempted back-up entry reaches the battlefield face up,
the new identity is recorded as back-face up. -/
theorem putCardBackUp_records (g : Game) (card : Nat) (o : GO) (face : SB.Perm)
    (profile : backFaceForEntry g card = some face) (found : objById g card = some o)
    (success : let shown := { g with objs := g.objs.map (presentBackForEntry card face g) }
      let moved := (EffI.move card .battlefield).run shown
      entryDestination g.evs.length card g.fresh moved = some .battlefield ∧
        (findBf moved g.fresh).isSome = true ∧ downNow moved g.fresh = false) :
    backUp ((putCardBackUp card).run g) g.fresh = true := by
  let shown := { g with objs := g.objs.map (presentBackForEntry card face g) }
  let moved := (EffI.move card .battlefield).run shown
  have reduced : (putCardBackUp card).run g =
      genRun (restoreAfterBackEntry g.evs.length card g.fresh o.p)
        (recordBackEntry g.evs.length card g.fresh) moved := by
    simp [putCardBackUp, EffI.run, profile, found, genRun, shown, moved]
  rw [reduced]
  change backUp (recordBackEntry g.evs.length card g.fresh moved) g.fresh = true
  change entryDestination g.evs.length card g.fresh moved = some .battlefield ∧
    (findBf moved g.fresh).isSome = true ∧ downNow moved g.fresh = false at success
  cases faceUp : backUp moved g.fresh
  · simp only [recordBackEntry, success.1, success.2.1, success.2.2, faceUp,
      beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true]
    simp [backUp]
  · simp [recordBackEntry, faceUp]

#guard
  let front : SB.Perm :=
    { id := 1, name := 60, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let back := { front with name := 61, ctype := 1 <<< SB.CT.creature, creatureOrBattle := true, tough := 2 }
  let card : GO := { zone := .graveyard, p := front, nrm := some front, alt := [back], lay := Lay.mdfc }
  let initial (object : GO) : Game := { objs := [object], pls := [], fresh := 2 }
  let input := initial card
  let stopped := { input with ext := fun tag =>
    if tag == ReplGame.rTag then
      [[-1, 0, 6, 1, ReplGame.zc .graveyard, ReplGame.zc .battlefield, 11, 0, 0, -1, 0]]
    else [] }
  let redirected := { input with ext := fun tag =>
    if tag == ReplGame.rTag then
      [[-1, 0, 6, 1, ReplGame.zc .graveyard, ReplGame.zc .battlefield, 2, ReplGame.zc .exile, 0, -1, 0]]
    else [] }
  let effect := ReplGame.replT (putCardBackUp 1)
  let entered := effect.run input
  let refused := effect.run stopped
  let exiled := effect.run redirected
  let ordinary := effect.run (initial { card with lay := 0 })
  let sorceryBack := effect.run (initial { card with alt := [front], nrm := some back, p := back })
  (findBf entered 2).any (fun o => o.p.name == 61 && o.p.tough == 2) && backUp entered 2 &&
    entered.evs == [.zone 1 2 .graveyard .battlefield] &&
    (objById refused 1).any (fun o => o.zone == .graveyard && o.p.name == 60) && refused.fresh == 2 &&
    (objById exiled 2).any (fun o => o.zone == .exile && o.p.name == 60) && !backUp exiled 2 &&
    ordinary.fresh == 2 && sorceryBack.fresh == 2

private def physicalTurnExample (layout : Nat) : Game :=
  let original : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1 }
  let other := { original with name := 2, power := 4 }
  let visible := { original with name := 3 }
  { objs := [{ zone := .battlefield, p := visible, lay := layout, cvo := some original,
               nrm := some original, alt := [other] }], pls := [], fresh := 2 }

example :
    let g := physicalTurnExample 0
    let run := (physicalFaceTurn (fun _ _ => true) (fun _ _ => none) 1).run g
    (run.tback, run.evs) = (g.tback, g.evs) := by decide

example :
    let run := (physicalFaceTurn (fun _ _ => true) (fun _ _ => none) 1 true).run
      (physicalTurnExample Lay.tdfc)
    (backUp run 1, run.evs, (findBf run 1).map (fun o => (o.p.name, o.cvo.map (·.name)))) =
      (true, [faceTurnEvent 1 true], some (3, some 2)) := by decide

#guard
  let g := physicalTurnExample Lay.tdfc
  let g := { g with objs := g.objs.map fun o => { o with p := o.cvo.getD o.p, cvo := none } }
  let turn := physicalFaceTurn (fun _ _ => true) (fun _ _ => none) 1
  let back := turn.run g
  let front := turn.run back
  (findBf back 1).any (fun o => o.p.name == 2 && o.p.power == 4 && o.p.ts == g.fresh) &&
    (findBf front 1).any (fun o => o.p.name == 1 && o.p.ctrl == 0 && o.p.ts == back.fresh) &&
    backUp back 1 && !backUp front 1

private def mergedTransformExample : Game :=
  let base : SB.Perm :=
    { id := 1, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := 1, kw := 2 ^ SB.Flag.trample }
  let front := { base with id := 2, name := 2, kw := 2 ^ SB.Flag.flying }
  let card : GO :=
    { zone := .phased, token := false, p := front, lay := Lay.tdfc,
      nrm := some front, alt := [{ front with name := 3, kw := 2 ^ SB.Flag.reach }], partOf := some 1 }
  { objs := [{ zone := .battlefield, token := false, p := base }, card]
    pls := [], fresh := 3 }

example :
    let result := (transformWithComponents (fun _ _ => false) (fun _ _ => none) 1 true).run mergedTransformExample
    (backUp result 1, backUp result 2, (objById result 2).map (·.p.name), result.evs) =
      (false, true, some 3, [faceTurnEvent 1 true]) := by decide

example :
    let result := (transformWithComponents (fun _ _ => false) (fun _ _ => none) 1 true).run mergedTransformExample
    (objById result 1).map (fun o =>
      (o.p.has SB.Flag.trample, o.p.has SB.Flag.flying, o.p.has SB.Flag.reach)) =
      some (true, false, true) := by decide

/-! ## 701.27i: a choice made as a face turns -/

private def turnQuietly (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC) (id : Nat)
    (converted : Bool) : EffI :=
  .gen (tfH can face id converted) (fun g => { tfG can face id g converted with objs := g.objs, evs := g.evs })
    (tfH_kept can face id converted) (tfG_book can face id converted)

private def recordFaceTurn (id : Nat) (converted : Bool) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [faceTurnEvent id converted] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def available (can : Game → Nat → Bool) (g : Game) (id : Nat) (converted : Bool) : Bool :=
  canTurnOver can g id converted && physicalTurnAllowed g id && !hasTransformComponents g id

/-- Configure the “as this permanent transforms” text by its new face.
The choice is part of the turn and completes before its event is emitted.
The same path handles converting. -/
def faceTurnWith (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC)
    (asItTurns : Bool → EffI) (id : Nat) (converted : Bool := false) : EffI :=
  .look (fun g => if available can g id converted then 1 else 0) fun allowed =>
    if allowed = 1 then
      .seq (turnQuietly can face id converted) (.look (fun g => if backUp g id then 1 else 0) fun side =>
        .seq (asItTurns (side == 1)) (recordFaceTurn id converted))
    else .prims 0 []

theorem faceTurnWith_cant (can face asItTurns id converted) (g : Game)
    (blocked : can g id = false) : (faceTurnWith can face asItTurns id converted).run g = g := by
  simp [faceTurnWith, available, canTurnOver, blocked, EffI.run, runPrims]

theorem faceTurnWith_event (can face asItTurns id converted) (g : Game)
    (allowed : available can g id converted = true) :
    let turning := (turnQuietly can face id converted).run g
    let chosen := (asItTurns (backUp turning id)).run turning
    ((faceTurnWith can face asItTurns id converted).run g).evs =
      chosen.evs ++ [faceTurnEvent id converted] := by
  simp only [faceTurnWith, allowed, ite_true, EffI.run]
  cases backUp ((turnQuietly can face id converted).run g) id <;> rfl

def faceChangedSince (g : Game) (id since : Nat) : Bool :=
  (g.evs.drop since).any (fun event => event == faceTurnEvent id false || event == faceTurnEvent id true)

/-- 701.27g / 701.28f: the caller supplies the event boundary from when the
ability went on the stack or the delayed ability was created. -/
def guardedFaceTurn (can : Game → Nat → Bool) (face : Nat → Bool → Option FaceC)
    (id since : Nat) (converted : Bool) : EffI :=
  physicalFaceTurn (fun g i => can g i && !faceChangedSince g i since) face id converted

theorem guardedFaceTurn_ignores (can face id since converted) (g : Game)
    (already : faceChangedSince g id since = true) :
    (guardedFaceTurn can face id since converted).run g = g := by
  simp [guardedFaceTurn, physicalFaceTurn, already, EffI.run, runPrims]

/-- 701.27f: apply the description to the permanent after either face-change action. -/
def turnsInto (v : GV) (id : Nat) (qualifies : GO → Bool) (event : Event) : Bool :=
  (event == faceTurnEvent id false || event == faceTurnEvent id true) &&
    (v.objs.find? (fun o => o.p.id == id && o.zone == .battlefield)).any qualifies

theorem turnsInto_faceTurn (v : GV) (id : Nat) (qualifies : GO → Bool) (converted : Bool)
    (o : GO) (found : v.objs.find? (fun x => x.p.id == id && x.zone == .battlefield) = some o)
    (matched : qualifies o = true) :
    turnsInto v id qualifies (faceTurnEvent id converted) = true := by
  cases converted <;> simp [turnsInto, found, matched]

/-- THEOREM (613.7f): a permanent on the battlefield whose first request is e gets timestamp g.fresh -/
theorem tfApply_ts (g : Game) (o : GO) (e : Nat × Option FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some e) : (tfO g o).p.ts = g.fresh := by
  unfold tfO; rw [if_pos hb, he]; obtain ⟨i, f⟩ := e; cases f <;> rfl

theorem tfF_timestamp (can face i) (g : Game) (o : GO)
    (allowed : canTurnOver can g i = true) (mem : o ∈ g.objs)
    (same : o.p.id = i) (battlefield : onBf o = true) :
    ∃ turned ∈ ((transformF can face i).run g).objs,
      turned.p.id = o.p.id ∧ turned.p.ts = g.fresh := by
  let request := tfRequest face i g
  have requestObjs : request.objs = g.objs := (turnOverG_book (fun _ _ => true) i g).1
  have found : request.tfq.find? (·.1 == o.p.id) =
      some (i, upFace face (turnOverG true g i) i) := by
    simp [request, tfRequest, same]
  refine ⟨tfO request o, ?_, (tfO_pure request o).1, ?_⟩
  · simp only [tfF_run, tfG, allowed, ite_true, tfApply]
    exact List.mem_map_of_mem (requestObjs ▸ mem)
  · rw [tfApply_ts request o _ battlefield found, tfRequest_fresh]

theorem tfF_advances (can face i) (g : Game) (o : GO)
    (allowed : canTurnOver can g i = true) (mem : o ∈ g.objs)
    (same : o.p.id = i) (battlefield : onBf o = true) :
    g.fresh + 1 ≤ ((transformF can face i).run g).fresh := by
  let request := tfRequest face i g
  have present : o ∈ request.objs := by
    unfold request tfRequest turnOverG
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> exact mem
  have earliest := tfApply_fresh_of_request request o (i, upFace face (turnOverG true g i) i)
    present battlefield (by simp [request, tfRequest, same])
  rw [tfRequest_fresh] at earliest
  simpa only [tfF_run, tfG, allowed, ite_true] using earliest

/-- 712.8: the face supplies the base keyword bits, parameterised keywords, colour and types.
The permanent retains its status bits. -/
theorem tfApply_face (g : Game) (o : GO) (i : Nat) (f : FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some (i, some f)) :
    (tfO g o).p.kw = f.kw ||| (o.p.kw &&& faceKeep) ∧ (tfO g o).p.kwp = f.kwp ∧
    (tfO g o).p.color = f.color ∧ (tfO g o).p.tyP = f.tyP := by
  unfold tfO; rw [if_pos hb, he]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- THEOREM: objects with no request (or off the battlefield) are unchanged -/
theorem tfApply_other (g : Game) (o : GO) (h : g.tfq.find? (·.1 == o.p.id) = none ∨ onBf o = false) :
    tfO g o = o := by
  unfold tfO; rcases h with h | h
  · split
    · rw [h]
    · rfl
  · rw [if_neg (by simp [h])]

/-- THEOREM (712.8 + 613.1e): layer 5 starts from the face's colour; colour effects apply on top -/
theorem colNow_face (g g' : Game) (o : GO) (i : Nat) (f : FaceC) (hb : onBf o = true)
    (he : g.tfq.find? (·.1 == o.p.id) = some (i, some f)) (hs : lsAll g' 5 .color = []) (hl : l1Hit g' o.p.id = false) :
    colNow g' (tfO g o).p = g'.ceffs.foldl (fun c e => if e.1 == o.p.id then (if e.2.1 then e.2.2.1 else c ||| e.2.2.1) else c) f.color := by
  have hf := tfApply_face g o i f hb he
  have hid : (tfO g o).p.id = o.p.id := (tfO_pure g o).1
  rw [colNow_old g' _ hs, l1_plain g' _ (by rw [hid]; exact hl)]; unfold colOld; rw [hf.2.2.1, hid]

/-- the request list is cleared by the application -/
theorem tfApply_clears (g : Game) : (tfApply g).tfq = [] := rfl

end CR.TransformFace
