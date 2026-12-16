import CR.ActEv
import CR.FaceDownLoop
import CR.GameToken
import CR.TransformFace
import CR.CovR93
import CR.CovW1_K25
/-!
# 701.53 incubate, 701.40a manifest, 701.62 manifest dread on the loop's effects (R24)

* 701.53a incubate N: create an Incubator token that ENTERS with N +1/+1 counters (614.1c: the
          counters are part of the entering, so one `created` event and no separate counter event):
          `incubateE inc n` = `EffI.token` with the profile's plus-one count raised by n.
          701.53b the Incubator profile (`inc`, colorless artifact; its back face is token data) is
          card data, not fixed here; the theorems hold for every profile.
* 701.40a/701.58a manifest/cloak: the card goes to the battlefield and the new object is face down
          (2/2, FaceDownLoop.prof22; cloak adds ward); 701.40f/701.58f no new object: nothing face down;
          701.40e/701.58e several cards one at a time (manyE)
          on the new object (400.7): `manifestE t`
* 701.62a manifest dread: of the two cards looked at, manifest the chosen one `m`, put the other `r`
          into the graveyard: `dreadCore m r`. Which two cards are the top two and which one is chosen
          are the player's look/choice (608.2d, card data of the instruction).
-/
namespace CR.KwIncubate
open CR CR.Gm CR.GameValid CR.FaceDownLoop

/-- 701.53a -/
def incubateE (inc : SB.Perm) (n : Nat) : EffI := .token { inc with plus := inc.plus + n }

theorem incubate_run (g : Game) (inc : SB.Perm) (n : Nat) :
    (incubateE inc n).run g = create g { inc with plus := inc.plus + n } := rfl

/-- 701.53a: one new token, on the battlefield, with exactly n more plus-one counters than the
profile, owned by its creator (111.2), with the next object id -/
theorem incubate_token (g : Game) (inc : SB.Perm) (n : Nat) :
    ∃ x ∈ ((incubateE inc n).run g).objs, x.token = true ∧ x.zone = .battlefield ∧ x.p.id = g.fresh ∧
      x.p.plus = inc.plus + n + g.entP1 (tokO g { inc with plus := inc.plus + n }) +
        (tokenEntryMods g (tokO g { inc with plus := inc.plus + n })).2 ∧ x.owner = inc.ctrl := by
  refine ⟨_, (create_new g _).2.2, rfl, rfl, by simp, ?_, rfl⟩
  rw [tokE_p]; simp [tokO, SB.Perm.setF]

/-- 614.1c: entering with counters is one event: the token's creation, no counter event -/
theorem incubate_evs (g : Game) (inc : SB.Perm) (n : Nat) :
    ((incubateE inc n).run g).evs = g.evs ++ [.created g.fresh] := (create_new g _).2.1

/-- incubate never touches an existing object -/
theorem incubate_keeps (g : Game) (inc : SB.Perm) (n : Nat) : ∀ o ∈ g.objs, o ∈ ((incubateE inc n).run g).objs :=
  create_keeps g _

/-- incubate 0 still creates the Incubator (with the profile's own counters) -/
theorem incubate_zero (g : Game) (inc : SB.Perm) : (incubateE inc 0).run g = create g inc := by
  simp [incubate_run]

/-! ## 701.53b: both faces and the Incubator's activated ability -/

def incubatorFront (name subtype player : Nat) : SB.Perm :=
  { id := 0, ctrl := player, tough := 0, damage := 0, dt := false, legend := false,
    name := name, ctype := 2 ^ SB.CT.artifact, subs := [subtype] }

def incubatorBack (name subtype player : Nat) : SB.Perm :=
  { incubatorFront name subtype player with
    ctype := 2 ^ SB.CT.artifact ||| 2 ^ SB.CT.creature, creatureOrBattle := true }

private def attachIncubatorFaces (front back : SB.Perm) (start : Nat) (g : Game) (o : GO) : GO :=
  if o.token && onBf o && (g.evs.drop start).contains (.created o.p.id) then
    { o with nrm := some front, alt := [back], lay := Lay.tdfc }
  else o

private theorem attachIncubatorFaces_kept (front back : SB.Perm) (start : Nat) (g : Game) :
    Kept (attachIncubatorFaces front back start g) := by
  intro o
  unfold attachIncubatorFaces
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Attach the printed faces to every Incubator actually created, including
additional tokens from a replacement effect. -/
def incubateFaces (frontName incubator backName phyrexian player n : Nat) : EffI :=
  let front := incubatorFront frontName incubator player
  let back := incubatorBack backName phyrexian player
  .look (·.evs.length) fun start =>
    .seq (incubateE front n) (.gen (attachIncubatorFaces front back start) id
      (attachIncubatorFaces_kept front back start) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))

theorem incubateFaces_token (g : Game) (frontName incubator backName phyrexian player n : Nat) :
    ∃ o ∈ ((incubateFaces frontName incubator backName phyrexian player n).run g).objs,
      o.p.id = g.fresh ∧ o.zone = .battlefield ∧ o.token = true ∧ o.lay = Lay.tdfc ∧
      o.nrm = some (incubatorFront frontName incubator player) ∧
      o.alt = [incubatorBack backName phyrexian player] := by
  let front := incubatorFront frontName incubator player
  let back := incubatorBack backName phyrexian player
  obtain ⟨o, member, token, zone, identity, _, _⟩ := incubate_token g front n
  let created := (incubateE front n).run g
  have logged : ((created.evs.drop g.evs.length).contains (.created o.p.id)) = true := by
    simp [created, incubate_evs, identity]
  refine ⟨attachIncubatorFaces front back g.evs.length created o, ?_, ?_⟩
  · exact List.mem_map_of_mem member
  · have event := List.contains_iff_mem.mp logged
    rw [identity] at event
    simp [attachIncubatorFaces, token, zone, event, identity, onBf, front, back]

private def physicalIncubator (frontName id : Nat) (g : Game) : Bool :=
  (objById g id).any (fun o =>
    onBf o && o.token && o.lay == Lay.tdfc && o.nrm.any (·.name == frontName) && !o.alt.isEmpty)

private def refreshIncubatorCounters (id : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == id && onBf o && TransformLoop.backUp g id &&
      !TransformFace.hasTransformComponents g id && o.cvo.isNone then
    { o with p := { o.p with power := o.p.plus - o.p.minus, tough := (o.p.plus : Int) - o.p.minus } }
  else o

private theorem refreshIncubatorCounters_kept (id : Nat) (g : Game) :
    Kept (refreshIncubatorCounters id g) := by
  intro o
  unfold refreshIncubatorCounters
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def transformIncubator (frontName id : Nat) : EffI :=
  let allowed := fun g => physicalIncubator frontName id g && !TransformLoop.backUp g id && !downNow g id
  .look (fun g => if allowed g then 1 else 0) fun can =>
    if can = 1 then .seq (TransformFace.physicalFaceTurn (fun g t => t == id && allowed g) (fun _ _ => none) id)
      (.gen (refreshIncubatorCounters id) (fun g => g) (refreshIncubatorCounters_kept id)
        (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩))
    else .prims 0 []

/-- Card data for the front face and the resolving activation. The named
front face has one activated ability, costing two generic mana. -/
def configureIncubator (rules : Rules) (frontName : Nat) : Rules :=
  { rules with
    ab := fun name => if name = frontName then [{ mana := { colored := {}, generic := 2 } }]
      else rules.ab name
    eff := fun key => if key.2 = 1 then
      .look (fun g => if physicalIncubator frontName key.1 g then 1 else 0) fun matchSource =>
        if matchSource = 1 then transformIncubator frontName key.1 else rules.eff key
      else rules.eff key }

theorem configureIncubator_front (rules : Rules) (frontName : Nat) :
    (configureIncubator rules frontName).ab frontName = [{ mana := { colored := {}, generic := 2 } }] := by
  simp [configureIncubator]

theorem incubator_does_not_flip_twice (frontName id : Nat) (g : Game)
    (back : TransformLoop.backUp g id = true) : (transformIncubator frontName id).run g = g := by
  simp [transformIncubator, back, EffI.run, runPrims]

/-- Cancel the provisional profile if entry was prevented or redirected. -/
def finishDownEntry (id : Nat) (g : Game) : Game :=
  if (findBf g id).isSome && id < g.fresh then g else
    { g with down := g.down.filter (·.1 != id), dkwp := g.dkwp.filter (·.1 != id) }

theorem finishDownEntry_book (id : Nat) : BookOnly (finishDownEntry id) := by
  intro g
  unfold finishDownEntry
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

#guard
  let g : Game := { objs := [], pls := [], fresh := 1 }
  let created := (incubateFaces 1 2 3 4 0 2).run g
  let flipped := (transformIncubator 1 1).run created
  (objById flipped 1).any (fun o => o.p.name == 3 && o.p.tough == 2 && o.p.plus == 2) &&
    TransformLoop.backUp flipped 1

#guard
  let g : Game := { objs := [], pls := [], fresh := 1 }
  let created := (incubateFaces 1 2 3 4 0 2).run g
  let copying := { created with objs := created.objs.map fun o =>
    { o with cvo := some o.p, p := { o.p with name := 9, tough := 5 } } }
  let flipped := (transformIncubator 1 1).run copying
  (objById flipped 1).any (fun o =>
    o.p.name == 9 && o.p.tough == 5 && o.p.plus == 2 && o.cvo.any (·.name == 3)) &&
    TransformLoop.backUp flipped 1

/-- 708.3, 701.40a, 701.58a: establish the prospective face-down
profile before the replacement-aware move. -/
def downOntoK (t : Nat) (prof : (Int × Int) × Nat) (kps : List (Nat × Nat)) : EffI :=
  .look (·.fresh) fun id =>
    .seq (faceDownKE id prof kps)
      (.seq (.move t .battlefield) (.book (finishDownEntry id) (finishDownEntry_book id)))

def downOnto (t : Nat) (prof : (Int × Int) × Nat) : EffI := downOntoK t prof []

def manifestE (t : Nat) : EffI := downOnto t prof22

theorem downOntoK_run (g : Game) (t : Nat) (prof kps) :
    (downOntoK t prof kps).run g =
      finishDownEntry g.fresh ((EffI.move t .battlefield).run (turnDownK g g.fresh prof kps)) := rfl

theorem downOntoK_blocked (id : Nat) (g : Game)
    (blocked : (findBf g id).isNone ∨ g.fresh ≤ id) :
    (finishDownEntry id g).down = g.down.filter (·.1 != id) ∧
    (finishDownEntry id g).dkwp = g.dkwp.filter (·.1 != id) := by
  rcases blocked with missing | unchanged
  · cases found : findBf g id <;> simp_all [finishDownEntry]
  · simp [finishDownEntry, Nat.not_lt.mpr unchanged]

private theorem move_down_records (g : Game) (t : Nat) (z : Zone) :
    ((EffI.move t z).run g).down = g.down ∧ ((EffI.move t z).run g).dkwp = g.dkwp := by
  simp only [EffI.run]
  split
  · exact ⟨rfl, rfl⟩
  · unfold StickerClock.renewMoved entZ moveFirst
    split <;> (split <;> exact ⟨rfl, rfl⟩)

theorem downOntoK_moved (g : Game) (t : Nat) (prof kps)
    (fresh : downOf g g.fresh = none)
    (entered : let moved := (EffI.move t .battlefield).run (turnDownK g g.fresh prof kps)
      (findBf moved g.fresh).isSome = true ∧ g.fresh < moved.fresh) :
    downOf ((downOntoK t prof kps).run g) g.fresh = some prof ∧
      downNow ((downOntoK t prof kps).run g) g.fresh = true ∧
      downKwp ((downOntoK t prof kps).run g) g.fresh = kps := by
  rw [downOntoK_run]
  change _ ∧ _ at entered
  rw [finishDownEntry, if_pos (by simp [entered.1, entered.2])]
  have records := move_down_records (turnDownK g g.fresh prof kps) t .battlefield
  have reads := turnDownK_reads g g.fresh prof kps fresh
  simpa only [downOf, downNow, downKwp, records.1, records.2] using reads

theorem manifest_down (g : Game) (t : Nat)
    (fresh : downOf g g.fresh = none)
    (entered : let moved := (EffI.move t .battlefield).run (turnDownK g g.fresh prof22 [])
      (findBf moved g.fresh).isSome = true ∧ g.fresh < moved.fresh) :
    downOf ((manifestE t).run g) g.fresh = some prof22 :=
  (downOntoK_moved g t prof22 [] fresh entered).1

/-- 701.62a: manifest the chosen card m, then the other card r goes to the graveyard -/
def dreadCore (m r : Nat) : EffI := .seq (manifestE m) (.move r .graveyard)

theorem dread_run (g : Game) (m r : Nat) :
    (dreadCore m r).run g = (EffI.move r .graveyard).run ((manifestE m).run g) := rfl

theorem dread_down (g : Game) (m r : Nat)
    (fresh : downOf g g.fresh = none)
    (entered : let moved := (EffI.move m .battlefield).run (turnDownK g g.fresh prof22 [])
      (findBf moved g.fresh).isSome = true ∧ g.fresh < moved.fresh) :
    downOf ((dreadCore m r).run g) g.fresh = some prof22 := by
  rw [dread_run]
  simpa only [downOf, (move_down_records ((manifestE m).run g) r .graveyard).1] using
    manifest_down g m fresh entered

def profCloak : (Int × Int) × Nat := ((2, 2), 2 ^ SB.Flag.ward)
def cloakKps : List (Nat × Nat) := [(SB.Flag.ward, 2)]
def cloakE (t : Nat) : EffI := downOntoK t profCloak cloakKps

theorem cloak_down (g : Game) (t : Nat)
    (fresh : downOf g g.fresh = none)
    (entered : let moved := (EffI.move t .battlefield).run (turnDownK g g.fresh profCloak cloakKps)
      (findBf moved g.fresh).isSome = true ∧ g.fresh < moved.fresh) :
    downOf ((cloakE t).run g) g.fresh = some profCloak :=
  (downOntoK_moved g t profCloak cloakKps fresh entered).1

theorem cloak_ward (g : Game) (t : Nat) (o : GO)
    (fresh : downOf g g.fresh = none) (hid : o.p.id = g.fresh)
    (entered : let moved := (EffI.move t .battlefield).run (turnDownK g g.fresh profCloak cloakKps)
      (findBf moved g.fresh).isSome = true ∧ g.fresh < moved.fresh)
    (hk : kwPEffsOf ((cloakE t).run g) o = []) (hP : lsAllP ((cloakE t).run g) = [])
    (hX : (((cloakE t).run g).ext lsTag).filterMap (UNow.uX ((cloakE t).run g)) = [])
    (hT : ((cloakE t).run g).txt.filter (·.1 == o.p.id) = [])
    (clear : keywordBanMask ((cloakE t).run g) o.p.id = 0) :
    wardCosts ((cloakE t).run g) o = [2] := by
  have read := downOntoK_moved g t profCloak cloakKps fresh entered
  have down : downNow ((cloakE t).run g) o.p.id = true := by rw [hid]; exact read.2.1
  unfold wardCosts
  rw [kwP6_down _ o down hk hP hX hT, clear, hid]
  unfold cloakE
  rw [read.2.2]
  rfl

/-- 701.40e/701.58e: several cards, one at a time, in the listed order -/
def manyE (f : Nat → EffI) (ts : List Nat) : EffI := ts.foldr (fun t e => .seq (f t) e) (.prims 0 [])

theorem manyE_cons (f : Nat → EffI) (t : Nat) (ts : List Nat) (g : Game) :
    (manyE f (t :: ts)).run g = (manyE f ts).run ((f t).run g) := rfl

/-- W3 (701.62a/b): manifest dread = the process above (dreadCore), then the manifest-dread event
[16, player, 1] (ActEv) -/
def dreadE (pl m r : Nat) : EffI := .seq (dreadCore m r) (ActEv.actEv 16 pl 1)

/-- THEOREM (701.62b): an ability that triggers whenever a player manifests dread triggers after the
whole process: its event is the last one logged, whatever was possible; the objects are the process's -/
theorem dread_event (pl m r : Nat) (g : Game) :
    ((dreadE pl m r).run g).evs = ((dreadCore m r).run g).evs ++ [.ext ActEv.evTag [16, (pl : Int), 1]] ∧
    ((dreadE pl m r).run g).objs = ((dreadCore m r).run g).objs :=
  ⟨ActEv.actEv_last 16 pl 1 _ (by decide), (ActEv.actEv_objs 16 pl 1 _).1⟩

/-! ## Manifest dread with an actual top-of-library choice -/

def dreadLookedAt (player : Nat) (g : Game) : List Nat :=
  ((CovW1_K25.lib g player).take 2).map (·.p.id)

private def dreadSuccessor (g : Game) (start card : Nat) : Option (Nat × Zone) :=
  ((g.evs.drop start).filterMap fun
    | .zone old new .library destination => if old == card then some (new, destination) else none
    | _ => none).head?

private def finishDreadCard (card : Nat) : List Nat → EffI
  | [id, 0] => markDownE id prof22
  | [id, 1] => .move id .graveyard
  | [_, _] => .prims 0 []
  | _ => .move card .graveyard

/-- Mark the chosen object face down only if it actually reached the
battlefield. A prevented move leaves the original card among the cards
to put in the graveyard. A visible redirected card keeps its new identity. -/
def manifestDreadCard (card : Nat) : EffI :=
  .look (·.evs.length) fun start =>
    .seq (.move card .battlefield)
      (ReplGame.lookL (fun g =>
        match dreadSuccessor g start card with
        | none => []
        | some (id, .battlefield) => [id, 0]
        | some (id, zone) =>
          if publicZ zone && zone != .graveyard && !downNow g id then [id, 1] else [id, 2])
        (finishDreadCard card))

private def dreadMoveChoice (player key : Nat) (cards : List Nat) : EffI :=
  match cards with
  | [] => .prims 0 []
  | first :: _ =>
    .look (fun g =>
      let preferred := g.picks (player, key)
      if cards.contains preferred then preferred else first) fun chosen =>
        .seq (manifestDreadCard chosen) (manyE (fun id => .move id .graveyard) (cards.erase chosen))

def manifestDreadCore (player key : Nat) : EffI :=
  ReplGame.lookL (dreadLookedAt player) fun cards =>
    CovR93.lookWhile player cards (dreadMoveChoice player key cards)

def manifestDread (player key : Nat) : EffI :=
  .seq (manifestDreadCore player key) (ActEv.actEv 16 player 1)

theorem manifestDread_topTwo (player key : Nat) (g : Game) :
    let cards := dreadLookedAt player g
    (manifestDreadCore player key).run g =
      CovR93.endVisibility g.rvl.length (cards.map (fun id => (id, some player)))
        ((dreadMoveChoice player key cards).run (CovR93.lookG player cards g)) := by
  unfold manifestDreadCore
  rw [ReplGame.lookL_run]
  rfl

theorem manifestDread_complete (player key : Nat) (g : Game) :
    ((manifestDread player key).run g).evs =
      ((manifestDreadCore player key).run g).evs ++ [.ext ActEv.evTag [16, (player : Int), 1]] :=
  ActEv.actEv_last 16 player 1 _ (by decide)

end CR.KwIncubate
