import CR.GameValidAll
import CR.Zones4
import CR.CopySpellLoop
set_option linter.deprecated false
/-!
# R96 (bundle B1, card faces): the loop's cast / land play through the choice of a set of characteristics

General facts about `FaceStep.fcstepF` (what `gstep`, hence `lstep`, runs for a player input), the
object the loop's cast puts on the stack (`toStack`), the object a spell becomes when it leaves the
stack (`moveStackObj`) and the copy the loop makes of a spell (`copyWG`), for a card printed with
alternative sets of characteristics (GO.nrm / GO.alt / GO.lay, Game.faceCh). Then the split-card
rules (709) and the double-faced-card rules (712) that these decide. All theorems are quantified
over every rules record, state and input; no card names.

Not claimed here (GAPS 370): a permanent with an alternative set in use that leaves the
battlefield keeps it until the card is next cast or played (the double-faced other-zones rule and 719.4 for permanents);
716.3d and the matching Omen rule (destinations); the Room designations (709 Rooms); meld pairs (713); name choices.
-/
namespace CR.CovR96a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-! ## what the loop runs -/

/-- while the game is on and the acting players are in it, gstep runs fcstepF on the input -/
theorem gstep_runs (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (ho : out s = false) :
    gstep R ctr cpy dest tgt legal X a s i = fcstepF R ctr cpy dest tgt legal X a s i := by
  simp [gstep, hg, ho]

/-- a card printed with one set of characteristics: the loop's cast is fcstep's, unchanged -/
theorem cast_plain (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = none) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      fcstep R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) := by
  simp [fcstepF, faceStep, ho, hn]

/-- a card printed with alternative sets: the cast is refused if the layout does not allow the
choice; otherwise it is fcstep's cast in the state with the chosen set in use, and if that cast
does not go through the game is exactly as before -/
theorem cast_eq (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (ordinary : (forceTransformed false s o || disturbTransformed R s alt o) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      if faceOK false o (announcedFace s j o fd) = true then
        faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j (announcedFace s j o fd)) (.castC j md x tg alt adds dv fd))
      else s := by
  simp [fcstepF, faceStep, hd, ho, hn, ordinary]

/-- the same for a land play -/
theorem land_eq (R ctr cpy dest tgt legal X a) (s : FC) (j : Nat) (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n) :
    fcstepF R ctr cpy dest tgt legal X a s (.land j) =
      if faceOK true o (s.cc.c.ps.s.g.faceCh j) = true then
        faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j (s.cc.c.ps.s.g.faceCh j)) (.land j))
      else s := by
  simp [fcstepF, faceStep, hd, ho, hn, forceTransformed, announcedFace]

/-- a choice the layout does not allow: nothing happens -/
theorem cast_refused (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (ordinary : (forceTransformed false s o || disturbTransformed R s alt o) = false)
    (hk : faceOK false o (announcedFace s j o fd) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s := by
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn ordinary]; simp [hk]

theorem land_refused (R ctr cpy dest tgt legal X a) (s : FC) (j : Nat) (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hk : faceOK true o (s.cc.c.ps.s.g.faceCh j) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.land j) = s := by
  rw [land_eq R ctr cpy dest tgt legal X a s j o n hd ho hn]; simp [hk]

/-! ## the state the cast is looked at in -/

/-- the k-th alternative set in use: every printed characteristic is that set's -/
theorem showAlt_alt (o : GO) (k : Nat) (f : SB.Perm) (h : o.alt[k]? = some f) :
    (o.showAlt (k + 1)).p = wear (o.castAlternate f) o.p := by
  simp [GO.showAlt, h]

theorem showAlt_alt_fields (o : GO) (k : Nat) (f : SB.Perm) (h : o.alt[k]? = some f)
    (layout : o.lay ≠ Lay.prototype) : (o.showAlt (k + 1)).p = wear f o.p := by
  simp [showAlt_alt o k f h, GO.castAlternate, layout]

theorem showAlt_alt_name (o : GO) (k : Nat) (f : SB.Perm) (h : o.alt[k]? = some f) :
    (o.showAlt (k + 1)).p.name = f.name := by
  simpa [wear] using congrArg SB.Perm.name (showAlt_alt o k f h)

/-- the normal set in use -/
theorem showAlt_zero (o : GO) (n : SB.Perm) (h : o.nrm = some n)
    (layout : o.lay ≠ Lay.fuse) : (o.showAlt 0).p = wear n o.p := by
  simp [GO.showAlt, GO.castNormal_other o layout, nrmP, h]

/-- 702.102b: the fused announcement carries the printed colors and
supertypes of both halves. -/
theorem fused_printed_color_supertype (o : GO) (normal left right : SB.Perm)
    (layout : o.lay = Lay.fuse) (normalFace : o.nrm = some normal)
    (halves : o.alt = [left, right]) :
    (o.showAlt 0).p.color = (left.color ||| right.color) ∧
      (o.showAlt 0).p.sup = (left.sup ||| right.sup) := by
  simp [GO.showAlt, GO.castNormal, layout, normalFace, halves, fusePrinted, wear]

/-- A fused stack spell obtains its card types from both half profiles. -/
theorem fused_stack_printed_types (base : Nat → TyV) (o : GO) (normal left right : SB.Perm)
    (layout : o.lay = Lay.fuse) (stack : o.zone = .stack) (normalFace : o.nrm = some normal)
    (halves : o.alt = [left, right]) (combined : o.p.name = normal.name)
    (byName : o.p.tyP = none) :
    combinedSplitTypes base o = some (splitPrintedTypes (printedTypes base left) (printedTypes base right)) := by
  simp [combinedSplitTypes, layout, stack, normalFace, halves, combined, byName]

/-- 712.6: the two printed profiles are applied independently. -/
theorem double_face_profiles (o : GO) (front back : SB.Perm)
    (normal : o.nrm = some front) (alternate : o.alt[0]? = some back)
    (layout : o.lay ≠ Lay.fuse) (nonprototype : o.lay ≠ Lay.prototype) :
    (o.showAlt 0).p = wear front o.p ∧ (o.showAlt 1).p = wear back o.p :=
  ⟨showAlt_zero o front normal layout, showAlt_alt_fields o 0 back alternate nonprototype⟩

/-- the choice changes nothing but the set in use: the card data stays -/
theorem showAlt_data (o : GO) (k : Nat) : (o.showAlt k).nrm = o.nrm ∧ (o.showAlt k).alt = o.alt ∧ (o.showAlt k).lay = o.lay ∧
    (o.showAlt k).zone = o.zone ∧ (o.showAlt k).owner = o.owner ∧ (o.showAlt k).p.id = o.p.id := by
  unfold GO.showAlt; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, GO.castNormal_id o⟩

/-- the hand card the cast finds in that state is the card with the chosen set in use -/
theorem hand_faceIn (s : FC) (j k pl : Nat) (o : GO) (h : findHand s.cc.c.ps.s.g pl j = some o) :
    findHand (faceIn s j k).cc.c.ps.s.g pl j = some (o.showAlt k) := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have e : ∀ x : GO, (faceH j k x).p.id = x.p.id ∧ (faceH j k x).zone = x.zone ∧ holderOf (faceH j k x) = holderOf x := fun x =>
    ⟨(faceH_kept j k x).1, (faceH_kept j k x).2.1, by simp [holderOf, (faceH_kept j k x).2.1, (faceH_kept j k x).2.2.2.1, (faceH_kept j k x).2.2.2.2]⟩
  show (s.cc.c.ps.s.g.objs.map (faceH j k)).find? (fun o => o.p.id == j && o.zone == .hand && holderOf o == pl) = _
  rw [List.find?_map]
  have ef : ((fun o : GO => o.p.id == j && o.zone == .hand && holderOf o == pl) ∘ faceH j k) =
      (fun o : GO => o.p.id == j && o.zone == .hand && holderOf o == pl) := by
    funext x; simp [Function.comp, (e x).1, (e x).2.1, (e x).2.2]
  rw [ef]
  have h' : s.cc.c.ps.s.g.objs.find? (fun o => o.p.id == j && o.zone == .hand && holderOf o == pl) = some o := h
  rw [h']
  simp [faceH, faceZ, hp.1.1, hp.1.2]

theorem cast_faceIn (s : FC) (j k pl : Nat) (o : GO) (h : findHand s.cc.c.ps.s.g pl j = some o) :
    findCast (faceIn s j k).cc.c.ps.s.g pl j = some (o.showAlt k) := by
  unfold findCast; rw [hand_faceIn s j k pl o h]

private theorem preparedFor_faceIn (s : FC) (j k player : Nat) :
    preparedFor (faceIn s j k).cc.c.ps.s.g player j = preparedFor s.cc.c.ps.s.g player j := by
  let g := s.cc.c.ps.s.g
  let selected := (faceIn s j k).cc.c.ps.s.g
  have battlefield (id : Nat) : findBf selected id = findBf g id := by
    unfold findBf
    change ((g.objs.map (faceH j k)).find? (fun o => o.p.id == id && onBf o)) = _
    rw [List.find?_map]
    have same : ((fun o : GO => o.p.id == id && onBf o) ∘ faceH j k) =
        (fun o : GO => o.p.id == id && onBf o) := by
      funext o
      have kept := faceH_kept j k o
      simp [Function.comp, onBf, kept.1, kept.2.1]
    rw [same]
    cases found : g.objs.find? (fun o => o.p.id == id && onBf o) with
    | none => rfl
    | some o =>
      have zone : o.zone = .battlefield := by
        have fields := List.find?_some found
        simp only [Bool.and_eq_true, onBf, beq_iff_eq] at fields
        exact fields.2
      simp [faceH, faceZ, zone]
  have source (o : GO) : (faceH j k o).prepareSource = o.prepareSource := by
    unfold faceH
    split
    · unfold GO.showAlt
      split
      · rfl
      · simp [GO.prepareSource]
    · rfl
  unfold preparedFor objById
  change (((g.objs.map (faceH j k)).find? (fun o => o.p.id == j)).bind
      (PrepareOne.controllerOf selected) == some player) = _
  rw [List.find?_map]
  have same : ((fun o : GO => o.p.id == j) ∘ faceH j k) = (fun o : GO => o.p.id == j) := by
    funext o
    simp [Function.comp, (faceH_kept j k o).1]
  rw [same]
  cases g.objs.find? (fun o => o.p.id == j) <;>
    simp [PrepareOne.controllerOf, PrepareOne.preparedPermanent, PrepareOne.sourceOf,
      source, battlefield, g]

/-- Selecting a face keeps the caster: only the zone, holder, and cast
permissions participate in caster selection. -/
theorem castPl_faceIn (s : FC) (j k : Nat) :
    castPl (faceIn s j k).cc.c.ps.s.g (faceIn s j k).cc.c.ps.holder j =
      castPl s.cc.c.ps.s.g s.cc.c.ps.holder j := by
  have identity :
      castIdentity (faceIn s j k).cc.c.ps.s.g j = castIdentity s.cc.c.ps.s.g j := by
    unfold castIdentity objById
    change ((s.cc.c.ps.s.g.objs.map (faceH j k)).find? (fun o => o.p.id == j)).map
        (fun o => (o.zone, holderOf o)) = _
    rw [List.find?_map]
    have key : ((fun o : GO => o.p.id == j) ∘ faceH j k) = (fun o : GO => o.p.id == j) := by
      funext o
      simp [Function.comp, (faceH_kept j k o).1]
    rw [key]
    cases s.cc.c.ps.s.g.objs.find? (fun o => o.p.id == j) with
    | none => rfl
    | some o =>
      have kept := faceH_kept j k o
      simp [kept.2.1, holderOf, kept.2.2.2.1, kept.2.2.2.2]
  have permissions :
      (fun player => preparedFor (faceIn s j k).cc.c.ps.s.g player j) =
        (fun player => preparedFor s.cc.c.ps.s.g player j) :=
    funext (preparedFor_faceIn s j k)
  unfold castPl
  rw [identity, permissions]
  rfl

/-- THEOREM (709.3a / 712.8c / 716.3a / 719.3a / 721.3a, general form): only the chosen set of
characteristics is evaluated. If the loop's announcement check (601.2b-c: modes, X, targets, not a
land) fails for the CHOSEN set's name, the cast does not happen, whatever the card's other sets
would allow; the check reads the state with the chosen set in use and no other set. -/
theorem chosen_evaluated (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hh : findHand s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder j) j = some o)
    (hk : s.cc.c.ps.s.g.faceCh j = k + 1) (hf : o.alt[k]? = some f)
    (hc : let prepared := faceIn s j (k + 1)
      let g := prepared.cc.c.ps.s.g
      let player := castPl g prepared.cc.c.ps.holder j
      choiceOK (resolutionCastRules (ckR R (o.showAlt (k + 1))) g player j f.name)
        g legal j f.name md x tg = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg) = s := by
  have hand : o.zone = .hand := by
    have found := List.find?_some hh
    simp only [Bool.and_eq_true, beq_iff_eq] at found
    exact found.1.2
  have ordinary : (forceTransformed false s o || disturbTransformed R s none o) = false := by
    simp [forceTransformed, disturbTransformed, transformCastCard, hand]
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg none [] [] false o n hd ho hn ordinary, announcedFace_up, hk]
  split
  · have hid : (o.showAlt (k + 1)).p.id = j := by
      rw [(showAlt_data o (k + 1)).2.2.2.2.2]
      have hp := List.find?_some hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1.1
    have hnm : (o.showAlt (k + 1)).p.name = f.name := showAlt_alt_name o k f hf
    rw [castC_illegal R ctr cpy dest tgt legal X a (faceIn s j (k + 1)) j md x tg (o.showAlt (k + 1)) hd
      (by rw [castPl_faceIn]; exact cast_faceIn s j (k + 1) _ o hh) (by rw [hid, hnm]; exact hc)]
    simp [faceBack, faceIn_fresh]
  · rfl

/-! ## the spell on the stack, the object it becomes, its copies -/

/-- THEOREM (709.3b / 712.6e / 716.3b / 719.3b / 721.3b, general form): the object the loop's cast
puts on the stack for a card with its k-th alternative set chosen has that set's characteristics
and no other (every printed value of the new object is the set's, f), as a new object (400.7). -/
theorem spell_has_chosen (g : Game) (o : GO) (k : Nat) (f : SB.Perm) (hf : o.alt[k]? = some f) :
    (({ o.showAlt (k + 1) with zone := Zone.stack, p := ({ (wear (o.castAlternate f) o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt (k + 1)) }).reborn } : GO)) ∈ (toStack g (o.showAlt (k + 1))).objs := by
  have h := (CR.Zones4.toStack_new g (o.showAlt (k + 1))).1
  rw [showAlt_alt o k f hf] at h; exact h

/-- 712.6b and 202.3b: a transformed spell uses the chosen
back face on the stack and takes its mana value from the front face. -/
theorem tdfc_stack_back_value (R : Rules) (g : Game) (o : GO) (front : SB.Perm)
    (layout : o.lay = Lay.tdfc) (stack : o.zone = .stack) (normal : o.nrm = some front)
    (faceup : downNow g o.p.id = false) (unchanged : l1Hit g o.p.id = false)
    (original : o.copy = false) (back : o.alt.any (fun f => f.name == o.p.name) = true) :
    CR.Dig.manaValueNow R g o = R.mv front.name + R.xs front.name * CR.Dig.manaCostX g o := by
  simp [CR.Dig.manaValueNow, CR.Dig.manaValueWithX, CR.Dig.manaCostNames, l1,
    layout, stack, normal, faceup, unchanged, original, back, Lay.meld, Lay.tdfc]

/-- 712.6d: the back-up permanent reads the front-face mana cost.
A permanent represented by a copy of that back face has value zero. -/
theorem tdfc_permanent_back_value (R : Rules) (g : Game) (o : GO) (front : SB.Perm)
    (layout : o.lay = Lay.tdfc) (battlefield : o.zone = .battlefield)
    (normal : o.nrm = some front) (faceup : downNow g o.p.id = false)
    (unchanged : l1Hit g o.p.id = false) (back : g.tback.any (·.1 == o.p.id) = true) :
    CR.Dig.manaValueNow R g o = if o.copy then 0 else R.mv front.name := by
  have offStack : o.zone ≠ .stack := by simp [battlefield]
  rw [CR.Dig.off_stack_mana_value _ _ _ offStack,
    CR.Dig.transform_back_mana_cost _ _ faceup unchanged layout back]
  cases copied : o.copy <;> simp [copied, normal]

/-- its name is the chosen set's name; the card's normal name is not on the stack -/
theorem spell_name (g : Game) (o : GO) (f : SB.Perm) :
    (({ (wear f o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf o }).reborn).name = f.name := by
  simp [wear]

/-- THEOREM (709.4 / 716.4 / 721.4, and the double-faced other-zones rule for a spell only; general form): a spell of a card printed
with alternative sets that leaves the stack for any zone but the battlefield becomes an object with
exactly the card's normal set of characteristics. -/
theorem off_stack_normal (g : Game) (t : Nat) (z : Zone) (o : GO) (n : SB.Perm)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hn : o.nrm = some n) (hz : z ≠ .battlefield) :
    { o with zone := z, token := o.token || (o.copy && z == .battlefield),
             p := wear n (({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn) } ∈ (moveStackObj g t z).objs := by
  have h := CR.CounterLoop.moveStack_obj g t z o hf
  have e : entCopyZ g o z (entS g o z (entO g o z ({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn)) =
      wear n (({ o.p with id := g.fresh, attached := none, ctrl := entCtl g o z, ts := g.fresh }).reborn) := by
    simp [entCopyZ_off _ _ _ _ hz, entS, entO, hz, nrmP, hn]
  simp only [stackMovedCard] at h
  rw [e] at h
  simpa [stackEntryCopy, hz] using h

/-- THEOREM (712.6e / 719.3b for the permanent, general form): a permanent spell that resolves
keeps the set of characteristics it had on the stack: the permanent has the same name. -/
theorem onto_bf_keeps (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hcp : g.entCp o = 0) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.name = o.p.name ∧
      x.nrm = o.nrm ∧ x.alt = o.alt ∧ x.lay = o.lay := by
  refine ⟨_, CR.CounterLoop.moveStack_obj g t .battlefield o hf, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO]

/-- 712.10: the ordinary battlefield entry of a resolved
double-faced spell preserves which printed face is in use. -/
theorem resolution_keeps_face (s : WG) (spell : Nat) (o : GO)
    (found : s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o)
    (destination : lsZ s spell .battlefield = .battlefield)
    (ordinary : let g := (lsS s spell .battlefield).g
      g.entCp o = 0 ∧ g.entBk o = false) :
    ∃ permanent ∈ (leaveStack s spell .battlefield).g.objs,
      permanent.zone = .battlefield ∧ permanent.p.id = s.g.fresh ∧
      permanent.nrm = o.nrm ∧ permanent.alt = o.alt ∧
      permanent.lay = o.lay ∧ permanent.altUp = o.altUp := by
  have lookedUp : (lsS s spell .battlefield).g.objs.find?
      (fun x => x.p.id == spell && x.zone == .stack) = some o := found
  obtain ⟨permanent, moved, zone, id, name, normal, others, layout⟩ :=
    onto_bf_keeps (lsS s spell .battlefield).g spell o lookedUp ordinary.1
  obtain ⟨_, leave⟩ := leaveStack_eq s spell .battlefield
  refine ⟨permanent, ?_, zone, id, normal, others, layout, ?_⟩
  · rw [leave, destination]
    exact moved
  · simp only [GO.altUp, normal, name]

/-- THEOREM (716.2b / 719.2a / 721.2b / 723.2b, general form): the existence and values of the
alternative sets are copied: the copy the loop makes of a spell has the same sets printed, the
same layout, and the same set in use. -/
theorem copy_keeps_sets (s : WG) (c : Option Nat) (o : GO)
    (faceUp : downNow s.g o.p.id = false) :
    (CR.CopySpellLoop.copyObj s c o).nrm = o.nrm ∧ (CR.CopySpellLoop.copyObj s c o).alt = o.alt ∧
    (CR.CopySpellLoop.copyObj s c o).lay = o.lay ∧ (CR.CopySpellLoop.copyObj s c o).p.name = o.p.name ∧
    (CR.CopySpellLoop.copyObj s c o).altUp = o.altUp := by
  simp [CR.CopySpellLoop.copyObj, spellCopyObject, spellCopyValues, GO.altUp, faceUp]

/-- the cast, the zone changes and the copy never drop the printed sets of a card -/
theorem toStack_keeps_data (g : Game) (o : GO) :
    ∃ x ∈ (toStack g o).objs, x.p.id = g.fresh ∧ x.nrm = o.nrm ∧ x.alt = o.alt ∧ x.lay = o.lay :=
  ⟨_, (CR.Zones4.toStack_new g o).1, by simp, rfl, rfl, rfl⟩

/-! ## 709 split cards -/

/-- THEOREM (709.3): a split card is not cast as the whole card: with no half chosen (and no fuse)
the loop refuses the cast. -/
theorem split_needs_half (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.split) (hk : s.cc.c.ps.s.g.faceCh j = 0) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s :=
  cast_refused R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.split, Lay.tdfc])
    (by simp [announcedFace, Lay.tdfc, Lay.mdfc, Lay.split, faceOK, hk, hl])

/-- a split card has two halves: a third "half" is refused -/
theorem split_two_halves (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.split) (hk : s.cc.c.ps.s.g.faceCh j = k + 3) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s :=
  cast_refused R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn
    (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.split, Lay.tdfc])
    (by simp [announcedFace, faceOK, hk, hl, Lay.tdfc, Lay.split, Lay.fuse, Lay.mdfc, Lay.adventure, Lay.omen, Lay.prototype])

/-- THEOREM (709.3a): only the chosen half of a split card is evaluated to see if it can be cast:
when the announcement check fails for the chosen half the cast is refused, whatever the other half
or the combined card would allow; and (709.3) the half is chosen before anything is put on the stack. -/
theorem split_only_chosen_half (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) (o : GO) (n f : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hh : findHand s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder j) j = some o)
    (_hl : o.lay = Lay.split) (hk : s.cc.c.ps.s.g.faceCh j = k + 1) (hf : o.alt[k]? = some f)
    (hc : let prepared := faceIn s j (k + 1)
      let g := prepared.cc.c.ps.s.g
      let player := castPl g prepared.cc.c.ps.holder j
      choiceOK (resolutionCastRules (ckR R (o.showAlt (k + 1))) g player j f.name)
        g legal j f.name md x tg = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg) = s :=
  chosen_evaluated R ctr cpy dest tgt legal X a s j md x tg o n f k hd ho hn hh hk hf hc

/-- a half of a split card may be chosen: the loop then runs its cast with that half in use -/
theorem split_half_cast (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.split) (hk : s.cc.c.ps.s.g.faceCh j = k + 1) (h2 : k < 2) (hlen : k < o.alt.length) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j (k + 1)) (.castC j md x tg alt adds dv fd)) := by
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.split, Lay.fuse, Lay.mdfc, Lay.tdfc])]
  rw [show announcedFace s j o fd = k + 1 by simp [announcedFace, hl, hk, Lay.split, Lay.tdfc, Lay.mdfc]]
  have : faceOK false o (k + 1) = true := by
    simp [faceOK, hl, Lay.split]; omega
  simp [this]

/-- THEOREM (709.2): a split card is one card: choosing a half makes no second object, in any zone
(the hand has as many cards as before, the game as many objects). -/
theorem split_one_card (s : FC) (j k pl : Nat) :
    (faceIn s j k).cc.c.ps.s.g.objs.length = s.cc.c.ps.s.g.objs.length ∧
    handSize (faceIn s j k).cc.c.ps.s.g pl = handSize s.cc.c.ps.s.g pl := by
  refine ⟨by simp [faceIn, setGame, SAct.run], ?_⟩
  show ((s.cc.c.ps.s.g.objs.map (faceH j k)).filter (isZ .hand pl)).length = _
  rw [List.filter_map, List.length_map]
  have e : (isZ .hand pl ∘ faceH j k) = isZ .hand pl := by
    funext x
    simp [Function.comp, isZ, holderOf, (faceH_kept j k x).2.1, (faceH_kept j k x).2.2.2.1, (faceH_kept j k x).2.2.2.2]
  rw [e]; rfl

/-- THEOREM (702.102a): fuse applies only while the card is in a player's hand: the whole card
(both halves, no half chosen) may be cast from the hand, and from no other zone. -/
theorem fuse_from_hand_only (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO) (n : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.fuse) (hk : s.cc.c.ps.s.g.faceCh j = 0) :
    (o.zone ≠ .hand → fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) = s) ∧
    (o.zone = .hand → fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv fd) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j 0) (.castC j md x tg alt adds dv fd))) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · exact cast_refused R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn
      (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.fuse, Lay.tdfc])
      (by simp [announcedFace, Lay.tdfc, Lay.mdfc, Lay.fuse, faceOK, hk, hl, Lay.split, Lay.fuse, hz])
  · rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv fd o n hd ho hn (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.split, Lay.fuse, Lay.mdfc, Lay.tdfc])]
    rw [show announcedFace s j o fd = 0 by simp [announcedFace, hl, hk, Lay.fuse, Lay.tdfc, Lay.mdfc]]
    have : faceOK false o 0 = true := by simp [faceOK, hl, Lay.split, Lay.fuse, hz]
    simp [this]

/-- Split spells need the cast input that can announce a half or fuse. -/
theorem split_requires_cast_announcement (R : Rules) (g : Game) (pl card : Nat) (o : GO)
    (found : findCast g pl card = some o) (layout : o.lay = Lay.split ∨ o.lay = Lay.fuse) :
    moveCostProhibited R g (.cast pl card) = true := by
  rcases layout with layout | layout <;>
    simp [moveCostProhibited, found, layout]

/-- 702.102c: a fused spell includes both halves' mana, hybrid
symbols, and printed occurrences of X in the cost proposal. -/
theorem fused_mana_cost (R : Rules) (o : GO) (left right : Nat)
    (fused : fusedCostParts o = some (left, right)) :
    (ckR R o).cost o.p.name = costPlus (R.cost left) (R.cost right) ∧
      (ckR R o).xs o.p.name = R.xs left + R.xs right ∧
      (ckR R o).hybridSymbols o.p.name none = R.hybridSymbols left none ++ R.hybridSymbols right none := by
  simp [ckR, fused]

#guard
  let combined : SB.Perm :=
    { id := 1, ctrl := 0, name := 40, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let left := { combined with name := 41 }
  let right := { combined with name := 42 }
  let card : GO := { zone := .hand, p := combined, nrm := some combined, alt := [left, right], lay := Lay.fuse }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun n => ⟨{}, if n == 41 then 1 else if n == 42 then 2 else 9, 0, {}⟩,
      sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [], main := true }
  let run (r : Rules) (half mana x : Nat) (hybridChoice : List Int := []) :=
    let board : Game :=
      { objs := [card], pls := [player, player], fresh := 2, faceCh := fun _ => half
        ext := fun tag => if tag == hybridCastChoiceTag then [0 :: 1 :: hybridChoice] else [] }
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := board }, active := 0, holder := 0, passes := 0 }, pools := [{ c := mana }, {}] } } }
    gstep r (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 x [])
  let fused := run rules 0 3 0
  let refused := run rules 0 2 0
  let half := run rules 2 2 0
  let variableCost := { rules with
    xs := fun n => if n == 41 || n == 42 then 1 else 0
    hybridSymbols := fun n alt =>
      if (n == 41 || n == 42) && alt.isNone then [(⟨{}, 1, 0, {}⟩, ⟨{}, 2, 0, {}⟩)] else [] }
  let paidBoth := run variableCost 0 9 2 [0, 0]
  let missingHalf := run variableCost 0 9 2 [0]
  (objById fused.cc.c.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 40) &&
    (fused.cc.c.pools.head?).any (·.c == 0) &&
    refused.cc.c.ps.s.stack.isEmpty && (refused.cc.c.pools.head?).any (·.c == 2) &&
    (objById half.cc.c.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 42) &&
    (half.cc.c.pools.head?).any (·.c == 0) &&
    paidBoth.cc.c.ps.s.stack == [(2, 0)] &&
    (paidBoth.cc.c.pools.head?).any (·.c == 0) &&
    missingHalf.cc.c.ps.s.stack.isEmpty && (missingHalf.cc.c.pools.head?).any (·.c == 9)

/-! ## 712 double-faced cards -/

/-- (nonmodal double-faced default, part of the second 712 characteristics rule only; not counted) a nonmodal double-faced card is cast with its front face up:
the loop refuses any choice of its back face at the cast (casting it "transformed" is a separate
permission), so the spell has the front face's characteristics. -/
theorem tdfc_front_only (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv (o : GO) (n : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.tdfc) (hk : s.cc.c.ps.s.g.faceCh j = k + 1)
    (ordinary : (forceTransformed false s o || disturbTransformed R s alt o) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv false) = s :=
  cast_refused R ctr cpy dest tgt legal X a s j md x tg alt adds dv false o n hd ho hn ordinary
    (by simp [faceOK, announcedFace, hk, hl, Lay.tdfc, Lay.split, Lay.fuse, Lay.mdfc, Lay.adventure, Lay.omen, Lay.prototype])

/-- 712.6b: without a transformed casting permission, the loop
offers only the front face of a nonmodal double-faced card. -/
theorem tdfc_default_cast (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat)
    (tg : List Tgt) alt adds dv (o : GO) (front : SB.Perm)
    (ready : s.cc.c.ps.stepDone = false) (found : objById s.cc.c.ps.s.g j = some o)
    (normal : o.nrm = some front) (layout : o.lay = Lay.tdfc)
    (ordinary : (forceTransformed false s o || disturbTransformed R s alt o) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv false) =
      if s.cc.c.ps.s.g.faceCh j = 0 then
        faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j 0)
          (.castC j md x tg alt adds dv false))
      else s := by
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv false o front ready found normal ordinary]
  cases choice : s.cc.c.ps.s.g.faceCh j <;>
    simp [faceOK, announcedFace, choice, layout, Lay.tdfc, Lay.split, Lay.fuse, Lay.mdfc, Lay.adventure, Lay.omen, Lay.prototype]

/-- THEOREM (712.8b): the player casting a modal double-faced card chooses which face they cast
before it is put onto the stack: either choice is accepted, and the loop's cast then runs with that
face in use. -/
theorem mdfc_choose_face (R ctr cpy dest tgt legal X a) (s : FC) (j md x : Nat) (tg : List Tgt) alt adds dv (o : GO) (n b : SB.Perm) (k : Nat)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hl : o.lay = Lay.mdfc) (hb : o.alt = [b]) (hk : s.cc.c.ps.s.g.faceCh j = k) (h1 : k ≤ 1) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC j md x tg alt adds dv false) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j k) (.castC j md x tg alt adds dv false)) := by
  rw [cast_eq R ctr cpy dest tgt legal X a s j md x tg alt adds dv false o n hd ho hn (by simp [forceTransformed, disturbTransformed, transformCastCard, hl, Lay.split, Lay.fuse, Lay.mdfc, Lay.tdfc])]
  rw [announcedFace_up, hk]
  have : faceOK false o k = true := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp [faceOK, hl, hb, Lay.mdfc, Lay.split, Lay.fuse]
  simp [this]

/-- 712.12: a permitted face-down cast of a double-faced card
evaluates the card's front-face permission and applies the face-down profile. -/
theorem double_faced_cast_face_down (R ctr cpy dest tgt legal X a) (s : FC)
    (card : Nat) (o : GO) (front : SB.Perm)
    (ready : s.cc.c.ps.stepDone = false)
    (found : objById s.cc.c.ps.s.g card = some o) (normal : o.nrm = some front)
    (layout : o.lay = Lay.tdfc ∨ o.lay = Lay.mdfc)
    (ordinary : (forceTransformed false s o || disturbTransformed R s none o) = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.castC card 0 0 [] none [] [] true) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s card 0)
        (.castC card 0 0 [] none [] [] true)) := by
  rw [cast_eq R ctr cpy dest tgt legal X a s card 0 0 [] none [] [] true o front ready found normal ordinary]
  rcases layout with layout | layout <;>
    simp [announcedFace, faceOK, layout, Lay.tdfc, Lay.mdfc, Lay.split, Lay.fuse]

#guard
  let front : SB.Perm :=
    { id := 1, ctrl := 0, name := 11, tough := 2, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.creature, creatureOrBattle := true }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let base : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 7, 0, {}⟩, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true }
  let run (layout : Nat) (rules : Rules) :=
    let card : GO :=
      { zone := .hand, p := front, nrm := some front
        alt := [{ front with name := 12 }], lay := layout }
    let board : Game := { objs := [card], pls := [player, player], fresh := 2, faceCh := fun _ => 1 }
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := board }, active := 0, holder := 0, passes := 0 }, pools := [{ c := 3 }, {}] } } }
    gstep rules (fun _ => none) (fun _ => none) (fun _ => .battlefield)
      (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [] none [] [] true)
  let allowed := { base with fdProf := fun n => if n == 11 then some ((2, 2), 0) else none }
  [Lay.tdfc, Lay.mdfc].all fun layout =>
    let cast := run layout allowed
    let g := cast.cc.c.ps.s.g
    let refused := (run layout base).cc.c.ps.s.g
    (objById g 2).any (fun o => o.zone == .stack && o.p.name == 11 && (l1 g o.p).name == 0) &&
      downNow g 2 && (cast.cc.c.pools.head?).any (·.c == 0) &&
      refused.fresh == 2 && !downNow refused 2

/-- THEOREM (712.6e, spell): a modal double-faced spell has only the characteristics of the face
that is up: cast with its back face chosen, the object on the stack is the back face's set. -/
theorem mdfc_spell_face_up (g : Game) (o : GO) (b : SB.Perm) (hb : o.alt = [b]) (hl : o.lay = Lay.mdfc) :
    (({ o.showAlt 1 with zone := Zone.stack, p := ({ (wear b o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn } : GO)) ∈ (toStack g (o.showAlt 1)).objs ∧
    (({ (wear b o.p) with id := g.fresh, ts := g.fresh, ctrl := holderOf (o.showAlt 1) }).reborn).name = b.name :=
  ⟨by simpa [GO.castAlternate, hl, Lay.mdfc, Lay.prototype] using spell_has_chosen g o 0 b (by simp [hb]), by simp [wear]⟩

/-- THEOREM (712.9): a modal double-faced card played as a land: the player chooses the face; the
other face may be chosen only on such a card, and the loop's land play then looks at the chosen
face (it must be a land by that face's own name, GameValidAllP3.mayLandF). -/
theorem mdfc_land_face (R ctr cpy dest tgt legal X a) (s : FC) (j : Nat) (o : GO) (n b : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hb : o.alt = [b]) (hk : s.cc.c.ps.s.g.faceCh j = 1) :
    (o.lay = Lay.mdfc → fcstepF R ctr cpy dest tgt legal X a s (.land j) =
      faceBack s (fcstep R ctr cpy dest tgt legal X a (faceIn s j 1) (.land j))) ∧
    (o.lay ≠ Lay.mdfc → fcstepF R ctr cpy dest tgt legal X a s (.land j) = s) := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [land_eq R ctr cpy dest tgt legal X a s j o n hd ho hn, hk]
    have : faceOK true o 1 = true := by simp [faceOK, hl, hb]
    simp [this]
  · exact land_refused R ctr cpy dest tgt legal X a s j o n hd ho hn
      (by simp [faceOK, hk, hl])

/-- 712.9, the land check: the chosen face is not a land: nothing is played -/
theorem mdfc_land_must_be_land (R ctr cpy dest tgt legal X a) (s : FC) (j : Nat) (o : GO) (n b : SB.Perm)
    (hd : s.cc.c.ps.stepDone = false) (ho : objById s.cc.c.ps.s.g j = some o) (hn : o.nrm = some n)
    (hh : findHand s.cc.c.ps.s.g s.pos.active j = some o)
    (hl : o.lay = Lay.mdfc) (hb : o.alt = [b]) (hk : s.cc.c.ps.s.g.faceCh j = 1) (hnl : R.isLand b.name = false) :
    fcstepF R ctr cpy dest tgt legal X a s (.land j) = s := by
  rw [(mdfc_land_face R ctr cpy dest tgt legal X a s j o n b hd ho hn hb hk).1 hl]
  have hm : mayLandF R (faceIn s j 1) j = false := by
    have hf := hand_faceIn s j 1 s.pos.active o hh
    have hnm : (o.showAlt 1).p.name = b.name := showAlt_alt_name o 0 b (by simp [hb])
    unfold mayLandF
    have ha : landActor R (faceIn s j 1) j = (faceIn s j 1).pos.active := by
      simp [landActor, findPlayableLand, show findHand (faceIn s j 1).cc.c.ps.s.g (faceIn s j 1).pos.active j = some (o.showAlt 1) from hf]
    simp only [ha]
    have : findHand (faceIn s j 1).cc.c.ps.s.g (faceIn s j 1).pos.active j = some (o.showAlt 1) := hf
    simp [findPlayableLand, this, hnm, hnl]
  have : fcstep R ctr cpy dest tgt legal X a (faceIn s j 1) (.land j) = faceIn s j 1 := by
    simp [fcstep, hd, hm, faceIn_done]
  rw [this]; simp [faceBack, faceIn_fresh]

#guard
  let startFace : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 0, damage := 0, dt := false,
      legend := false, ctype := 2 ^ SB.CT.sorcery }
  let left := { startFace with name := 11, color := 1, sup := 2 }
  let right := { startFace with name := 12, color := 4, sup := 4 }
  let fused : GO :=
    { zone := .hand, p := startFace, nrm := some startFace, alt := [left, right], lay := Lay.fuse }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let ext := fun tag : Nat => if tag = fusedResolutionTag then ([[10, 11, 12, 1, 2]] : List (List Int)) else []
  let printedType (name : Nat) : TyV :=
    if name == 11 then ⟨2 ^ SB.CT.sorcery, false, [7]⟩
    else if name == 12 then ⟨2 ^ SB.CT.instant, false, [8]⟩ else ⟨0, false, []⟩
  let board : Game := { objs := [fused], pls := [player, player], fresh := 2, ext, tbase := printedType }
  let combinedType (g : Game) (o : GO) : Bool :=
    let types := tyGT g o
    types.ctype == (2 ^ SB.CT.sorcery ||| 2 ^ SB.CT.instant) && types.subs == [7, 8]
  let halfDone (half spell : Nat) := Event.ext 79 [(half : Int), (spell : Int)]
  let log (event : Event) : EffI :=
    .book (fun g => { g with evs := g.evs ++ [event] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
  let traceTargets (spell mode : Nat) : EffI :=
    .book (fun g =>
      let trace := (fusedTargetsInEffect g spell).map fun targets =>
        let seats := targets.map (fun t => match t with | .pl seat => (seat : Int) | .obj id => -((id : Int) + 1))
        Event.ext fusedTargetTag ((spell : Int) :: (mode : Int) :: seats)
      { g with evs := g.evs ++ trace.toList })
      (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      effMX := fun key mode x _ =>
        let runHalf : EffI :=
          if x != 2 then .prims 0 []
          else if mode == 1 || mode == 3 then log (halfDone mode key.1)
          else .look (fun g => if g.evs.contains (halfDone (mode - 1) key.1) then 1 else 0)
            (fun seen => if seen == 1 then log (halfDone mode key.1) else .prims 0 [])
        .seq runHalf (traceTargets key.1 mode)
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => true,
      xs := fun name => if name == 11 then 1 else 0,
      modes := fun name => if name == 10 then 3 else 1,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let priority : PS := { s := { g := board }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [{ c := 2 }, {}] } } }
  let step := fcstepF rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let spell := step start (.castC 1 0 2 [])
  let foreign :=
    { start with
      cc.c.ps.s.g.objs := [{ fused with owner := 1 }]
      cc.c.ps.s.g.fcast := [(0, 1, none)] }
  let foreignFused := step foreign (.castC 1 0 0 [])
  let foreignHalf := step { foreign with cc.c.ps.s.g.faceCh := fun _ => 1 } (.castC 1 0 0 [])
  let finish (s : FC) := step (step s (.m .pass)) (.m .pass)
  let resolved := finish spell
  let choseModes := { start with
    cc.c.ps.s.g.ext := fun tag => if tag == fusedResolutionTag then [[10, 11, 12, 1, 3, 4]] else [] }
  let modeSpell := step choseModes (.castC 1 1 2 [])
  let refusedMode := step choseModes (.castC 1 0 2 [])
  let modeResolved := finish modeSpell
  let modeCopy := { modeSpell with cc.c.ps.s := copyWG modeSpell.cc.c.ps.s 2 (some 0) }
  let modeCopyResolved := finish modeCopy
  let copied := { spell with cc.c.ps.s := copyWG spell.cc.c.ps.s 2 (some 0) }
  let copyResolved := finish copied
  let halfEvents (s : FC) := s.cc.c.ps.s.g.evs.filter fun event =>
    match event with
    | .ext 79 [_, _] => true
    | _ => false
  let targeting := { rules with
    ntg := fun name _ => if name == 10 then 3 else if name == 11 then 2 else 1
    tinst := fun name _ => if name == 11 then [2] else [] }
  let castTargets := fcstepF targeting (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let sharedTarget := castTargets start (.castC 1 0 2 [.pl 0, .pl 1, .pl 1])
  let repeatedTarget := castTargets start (.castC 1 0 2 [.pl 1, .pl 1, .pl 0])
  let finishTargeted (s : FC) := castTargets (castTargets s (.m .pass)) (.m .pass)
  let targetResolved := finishTargeted sharedTarget
  let targetCopy := { sharedTarget with cc.c.ps.s := copyWG sharedTarget.cc.c.ps.s 2 (some 0) }
  let retargeted := { targetCopy with cc.c.ps.s.g.ext := fun tag =>
    if tag == 52 then [[3, 2, 0, 0]] else targetCopy.cc.c.ps.s.g.ext tag }
  let targetCopyResolved := finishTargeted retargeted
  let targetEvents (s : FC) := s.cc.c.ps.s.g.evs.filter fun e =>
    match e with | .ext tag _ => tag == fusedTargetTag | _ => false
  let optional := { rules with
    ntg := fun _ _ => 1, minTg := fun name _ => if name == 10 then none else some 0 }
  let optionalStep := fcstepF optional (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false
  let chooseBoundary (boundary : Int) : FC := { start with cc.c.ps.s.g.ext := fun tag =>
    if tag == fusedTargetChoiceTag then [[2, 10, 0, boundary]] else board.ext tag }
  let chosen := optionalStep (chooseBoundary 1) (.castC 1 0 2 [.pl 1])
  let chosenResolved := optionalStep (optionalStep chosen (.m .pass)) (.m .pass)
  let invalidBoundary := optionalStep (chooseBoundary 2) (.castC 1 0 2 [.pl 1])
  modeSpell.cc.c.ps.s.stack == [(2, 0)] && refusedMode.cc.c.ps.s.stack.isEmpty &&
    halfEvents modeResolved == [halfDone 3 2, halfDone 4 2] &&
    halfEvents modeCopyResolved == [halfDone 3 3, halfDone 4 3] &&
    foreignFused.cc.c.ps.s.stack.isEmpty &&
    (objById foreignHalf.cc.c.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 11) &&
    invalidBoundary.cc.c.ps.s.stack.isEmpty &&
    targetEvents chosenResolved == [.ext fusedTargetTag [2, 1, 1], .ext fusedTargetTag [2, 2]] &&
    sharedTarget.cc.c.ps.s.stack == [(2, 0)] &&
    targetEvents targetResolved == [.ext fusedTargetTag [2, 1, 0, 1], .ext fusedTargetTag [2, 2, 1]] &&
    targetEvents targetCopyResolved == [.ext fusedTargetTag [3, 1, 0, 1], .ext fusedTargetTag [3, 2, 0]] &&
    (fusedTargetsInEffect targetCopyResolved.cc.c.ps.s.g 3).isNone &&
    repeatedTarget.cc.c.ps.s.stack.isEmpty &&
    repeatedTarget.cc.c.ps.s.g.fresh == start.cc.c.ps.s.g.fresh &&
    spell.cc.c.ps.s.stack == [(2, 0)] && (spell.cc.c.pools.head?).any (·.c == 0) &&
    (objById spell.cc.c.ps.s.g 2).any
      (fun o => colNow spell.cc.c.ps.s.g o.p == 5 && o.p.sup == 6 && combinedType spell.cc.c.ps.s.g o) &&
    (objById copied.cc.c.ps.s.g 3).any
      (fun o => colNow copied.cc.c.ps.s.g o.p == 5 && o.p.sup == 6 && combinedType copied.cc.c.ps.s.g o) &&
    (objById foreignHalf.cc.c.ps.s.g 2).any
      (fun o => colNow foreignHalf.cc.c.ps.s.g o.p == 1 && o.p.sup == 2) &&
    halfEvents resolved == [halfDone 1 2, halfDone 2 2] &&
    copied.cc.c.ps.s.stack == [(3, 0), (2, 0)] &&
    copyResolved.cc.c.ps.s.stack == [(2, 0)] &&
    halfEvents copyResolved == [halfDone 1 3, halfDone 2 3]

end CR.CovR96a
