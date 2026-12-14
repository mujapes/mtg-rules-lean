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

private def wearIncubatorBack (id : Nat) (g : Game) (o : GO) : GO :=
  if o.p.id == id && onBf o && TransformLoop.backUp g id then
    match o.alt.head? with
    | none => o
    | some back =>
      let p := wear back o.p
      { o with p := { p with power := p.plus - p.minus, tough := (p.plus : Int) - p.minus } }
  else o

private theorem wearIncubatorBack_kept (id : Nat) (g : Game) : Kept (wearIncubatorBack id g) := by
  intro o
  unfold wearIncubatorBack
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def transformIncubator (frontName id : Nat) : EffI :=
  let allowed := fun g => physicalIncubator frontName id g && !TransformLoop.backUp g id && !downNow g id
  .look (fun g => if allowed g then 1 else 0) fun can =>
    if can = 1 then .seq (TransformFace.transformF (fun g t => t == id && allowed g) (fun _ _ => none) id)
      (.gen (wearIncubatorBack id) (fun g => g) (wearIncubatorBack_kept id)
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

/-- 701.40a/701.58a (R24): put card t onto the battlefield and turn the NEW object face down with
profile prof; 701.40f/701.58f: if the card did not get onto the battlefield (no new object: the
object counter did not move), nothing is turned face down -/
def downOnto (t : Nat) (prof : (Int × Int) × Nat) : EffI :=
  .bind (.move t .battlefield) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then markDownE j prof else .prims 0 []))

/-- 701.40a: manifest = face down with the 2/2 profile -/
def manifestE (t : Nat) : EffI := downOnto t prof22

theorem downOnto_moved (g : Game) (t : Nat) (prof) (h : g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOnto t prof).run g = turnDown ((EffI.move t .battlefield).run g) g.fresh prof := by
  have e : (downOnto t prof).run g = ((fun b => if b = 1 then markDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_pos h]; rfl

/-- 701.40f/701.58f: the card stayed where it was: nothing is turned face down -/
theorem downOnto_blocked (g : Game) (t : Nat) (prof) (h : ¬ g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOnto t prof).run g = (EffI.move t .battlefield).run g := by
  have e : (downOnto t prof).run g = ((fun b => if b = 1 then markDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_neg h]; rfl

/-- 701.40a/708.2a: the manifested object is face down with the 2/2 profile -/
theorem manifest_down (g : Game) (t : Nat) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) :
    downOf ((manifestE t).run g) g.fresh = some prof22 := by
  unfold manifestE; rw [downOnto_moved g t _ hm, turnDown_new _ _ _ h]; simp [downOf]

/-- 708.3: turning it face down adds no object and no event beyond the move -/
theorem manifest_objs (g : Game) (t : Nat) :
    ((manifestE t).run g).objs = ((EffI.move t .battlefield).run g).objs ∧
    ((manifestE t).run g).evs = ((EffI.move t .battlefield).run g).evs := by
  unfold manifestE
  by_cases hm : g.fresh < ((EffI.move t .battlefield).run g).fresh
  · rw [downOnto_moved g t _ hm]; exact ⟨run_objs _ _ _, run_evs _ _ _⟩
  · rw [downOnto_blocked g t _ hm]; exact ⟨rfl, rfl⟩

/-- 701.62a: manifest the chosen card m, then the other card r goes to the graveyard -/
def dreadCore (m r : Nat) : EffI := .seq (manifestE m) (.move r .graveyard)

theorem dread_run (g : Game) (m r : Nat) :
    (dreadCore m r).run g = (EffI.move r .graveyard).run ((manifestE m).run g) := rfl

/-- 701.62a: the manifested card is face down after the whole instruction: putting the other card
into the graveyard does not touch the face-down record -/
theorem dread_down (g : Game) (m r : Nat) (hm : g.fresh < ((EffI.move m .battlefield).run g).fresh)
    (h : downOf ((EffI.move m .battlefield).run g) g.fresh = none) :
    downOf ((dreadCore m r).run g) g.fresh = some prof22 := by
  rw [dread_run]
  have e : ((EffI.move r .graveyard).run ((manifestE m).run g)).down = ((manifestE m).run g).down := by
    simp only [EffI.run]; split
    · rfl
    · simp [moveFirst]; split <;> rfl
  have e2 : downOf ((EffI.move r .graveyard).run ((manifestE m).run g)) g.fresh = downOf ((manifestE m).run g) g.fresh := by
    simp only [downOf, e]
  rw [e2]; exact manifest_down g m hm h

/-- 701.58a cloak: face down with the 2/2 profile carrying ward (keyword bit Flag.ward) and, R27
(GAPS 330a), the ward cost {2} as the profile's keyword parameter (Game.dkwp) -/
def profCloak : (Int × Int) × Nat := ((2, 2), 2 ^ SB.Flag.ward)

def cloakKps : List (Nat × Nat) := [(SB.Flag.ward, 2)]

/-- downOnto with profile keyword parameters -/
def downOntoK (t : Nat) (prof : (Int × Int) × Nat) (kps : List (Nat × Nat)) : EffI :=
  .bind (.move t .battlefield) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then faceDownKE j prof kps else .prims 0 []))

theorem downOntoK_moved (g : Game) (t : Nat) (prof kps) (h : g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOntoK t prof kps).run g = turnDownK ((EffI.move t .battlefield).run g) g.fresh prof kps := by
  have e : (downOntoK t prof kps).run g = ((fun b => if b = 1 then faceDownKE g.fresh prof kps else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_pos h]; rfl

/-- 701.58f: nothing got onto the battlefield: nothing face down, no parameters recorded -/
theorem downOntoK_blocked (g : Game) (t : Nat) (prof kps) (h : ¬ g.fresh < ((EffI.move t .battlefield).run g).fresh) :
    (downOntoK t prof kps).run g = (EffI.move t .battlefield).run g := by
  have e : (downOntoK t prof kps).run g = ((fun b => if b = 1 then faceDownKE g.fresh prof kps else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .battlefield).run g).fresh then 1 else 0)).run ((EffI.move t .battlefield).run g) := rfl
  rw [e, if_neg h]; rfl

def cloakE (t : Nat) : EffI := downOntoK t profCloak cloakKps

theorem cloak_down (g : Game) (t : Nat) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) :
    downOf ((cloakE t).run g) g.fresh = some profCloak := by
  unfold cloakE; rw [downOntoK_moved g t _ _ hm]; exact (turnDownK_reads _ _ _ _ h).1

/-- THEOREM (701.58a + 702.21a, GAPS 330a): the cloaked object (the new object, id = the old
object counter), with no layer-6 effects on it, has exactly one ward instance and it costs {2},
whatever the card's printed ward costs; so GameTrig.wardFires asks {2} for it -/
theorem cloak_ward (g : Game) (t : Nat) (o : GO) (hm : g.fresh < ((EffI.move t .battlefield).run g).fresh)
    (h : downOf ((EffI.move t .battlefield).run g) g.fresh = none) (hid : o.p.id = g.fresh)
    (hk : kwPEffsOf ((cloakE t).run g) o = []) (hP : lsAllP ((cloakE t).run g) = []) (hX : (((cloakE t).run g).ext lsTag).filterMap (UNow.uX ((cloakE t).run g)) = [])
    (hT : ((cloakE t).run g).txt.filter (·.1 == o.p.id) = []) :
    wardCosts ((cloakE t).run g) o = [2] := by
  have e : (cloakE t).run g = turnDownK ((EffI.move t .battlefield).run g) g.fresh profCloak cloakKps := by
    unfold cloakE; exact downOntoK_moved g t _ _ hm
  have r := turnDownK_reads _ g.fresh profCloak cloakKps h
  have hd : downNow ((cloakE t).run g) o.p.id = true := by rw [e, hid]; exact r.2.1
  unfold wardCosts; rw [kwP6_down _ o hd hk hP hX hT, hid, e, r.2.2]; rfl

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
