import CR.GameValidP3
import CR.ReplGame
import CR.GameTrig
import CR.StickerComponent
/-!
# W1b K14 + K09: components of melded/merged permanents (GO.partOf) and regeneration in the SBA round

W1b hub: a card that is a component of a melded or merged permanent i has GO.partOf = some i and sits
in zone .phased (no reader of the battlefield sees it); the permanent itself carries the characteristics
(713.4/731.2). The SBA round (Gm.act) moves every component of a permanent that has left the battlefield
to the zone that permanent went to (713.8, 731.3). The meld step (`meldH`, an EffI.gen after the loop's
own moves put card a onto the battlefield and card b into the component zone) writes the combined back
face onto a and links b; the merge step (`mergeH`) links component x under or on top of permanent t.
Also W1b: a regeneration shield made this turn replaces destruction by damage in the SBA round.
Quantified over every game, object and card data; no card names.
-/
namespace CR.CovW1b_K14
open CR CR.Gm CR.GameValid

/-! ## meld (701.42a, 713.x) -/

/-- the meld step: main object na gets the combined back face `face` (a copiable-value change: its own
values kept in GO.cvo, restored when it leaves, 713.5a) and the commander designation of either card
(903.3b); card nb becomes its component -/
def meldH (na nb : Nat) (face : SB.Perm) (g : Game) (o : GO) : GO :=
  if o.p.id == na && onBf o then
    { o with cvo := some (o.cvo.getD o.p), p := wear face o.p,
             cmdr := o.cmdr <|> ((g.objs.find? (·.p.id == nb)).bind (·.cmdr)) }
  else if o.p.id == nb && o.zone == .phased then { o with partOf := some na } else o

theorem meldH_kept (na nb : Nat) (face : SB.Perm) (g : Game) : Kept (meldH na nb face g) := fun o => by
  unfold meldH; split
  · exact ⟨by simp [wear], rfl, rfl, rfl, by simp [wear]⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem id_book : BookOnly (fun g => g) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def meldStep (na nb : Nat) (face : SB.Perm) : EffI :=
  .gen (meldH na nb face) (StickerComponent.join true .phased nb na) (meldH_kept na nb face)
    (StickerComponent.join_book true .phased nb na)

theorem meldStep_stickers (na nb : Nat) (face : SB.Perm) (g : Game)
    (legal : StickerComponent.canAdopt g .phased nb na = true) :
    ((meldStep na nb face).run g).ext StickerTrace.tag =
      StickerComponent.joinedRows g nb na true :=
  StickerComponent.join_rows true .phased nb na g legal

/-- 701.42a / 713.1a / 713.6 / 713.5c / 903.3b: after the meld step, the two cards are ONE permanent on the
battlefield (na) with only the combined back face's characteristics (status kept), the other card is its
component and is not on the battlefield, and the permanent is a commander if either card was -/
theorem meld_one_permanent (na nb : Nat) (face : SB.Perm) (g : Game) (a b : GO) (ha : a ∈ g.objs) (hb : b ∈ g.objs)
    (hai : a.p.id = na) (haz : a.zone = .battlefield) (hbi : b.p.id = nb) (hbz : b.zone = .phased) (hne : na ≠ nb) :
    ∃ x ∈ ((meldStep na nb face).run g).objs, ∃ y ∈ ((meldStep na nb face).run g).objs,
      x.p = wear face a.p ∧ x.zone = .battlefield ∧ x.cvo = some (a.cvo.getD a.p) ∧
      x.cmdr = (a.cmdr <|> ((g.objs.find? (·.p.id == nb)).bind (·.cmdr))) ∧
      y.partOf = some na ∧ y.zone = .phased ∧ y.p.id = nb := by
  refine ⟨meldH na nb face g a, List.mem_map_of_mem ha, meldH na nb face g b, List.mem_map_of_mem hb, ?_⟩
  have hbn : (b.p.id == na) = false := by simp [hbi]; exact fun h => hne h.symm
  simp [meldH, hai, haz, onBf, hbn, hbi, hbz]

/-- 713.5a: a melded card that leaves the battlefield has only its front face (normal) characteristics
again: the battlefield mover restores the card's own values (GO.cvo) and its normal set -/
theorem meld_leaves_front (g : Game) (t : Nat) (z : Zone) (o : GO) (c n : SB.Perm) (hf : findBf g t = some o)
    (hc : o.cvo = some c) (hn : o.nrm = some n) :
    ∃ x ∈ (moveBf g t z).objs, x.p.name = n.name ∧ x.p.ctype = n.ctype ∧ x.cvo = none :=
  ⟨{ o with zone := z, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o z, ts := g.fresh }).reborn },
    by simp [moveBf, hf], by simp [leaveP, nrmP, hc, hn, wear], by simp [leaveP, nrmP, hc, hn, wear], rfl⟩

/-- 701.42b / 701.42c: the meld instruction checks first; cards that can't be melded (tokens, not a meld
pair by card data) stay where they are: the guarded meld changes nothing -/
def meldE (ok : Game → Bool) (e : EffI) : EffI :=
  .look (fun g => if ok g then 1 else 0) fun k => if k = 1 then e else .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem meld_refused (ok : Game → Bool) (e : EffI) (g : Game) (h : ok g = false) : (meldE ok e).run g = g := by
  simp [meldE, EffI.run, h]

/-- The two front-face names and the characteristics of their combined face. -/
structure MeldPair where
  first : Nat
  second : Nat
  combined : SB.Perm

private def exileMeldCard (g : Game) (id : Nat) : Option GO :=
  (objById g id).filter (fun o =>
    o.zone == .exile && o.lay == Lay.meld && !o.token && !o.copy && !o.emblem && !downNow g id)

def meldPairFace (pairs : List MeldPair) (a b : Nat) (g : Game) : Option SB.Perm := do
  if a == b then none else do
    let left ← exileMeldCard g a
    let right ← exileMeldCard g b
    let pair ← pairs.find? fun row => row.first != row.second &&
      ((row.first == left.p.name && row.second == right.p.name) ||
       (row.second == left.p.name && row.first == right.p.name))
    some pair.combined

private def meldArrival (a b : Nat) : EffI := .seq (.move a .battlefield) (.move b .phased)

private def meldReceipts (a b : Nat) (g : Game) : List Nat :=
  let preview := (ReplGame.replT (meldArrival a b)).run g
  let events := preview.evs.drop g.evs.length
  let identity := fun old target => events.findSome? fun
    | .zone source new .exile destination =>
      if source == old && destination == target then some new else none
    | _ => none
  match identity a .battlefield, identity b .phased with
  | some permanent, some component =>
    if (findBf preview permanent).isSome &&
       (objById preview component).any (fun o => o.zone == .phased) then [permanent, component]
    else []
  | _, _ => []

/-- Meld two face-up exiled cards using the supplied card data. Resolve the
normal moves only after both destinations pass the replacement preview. -/
def meldFromExile (pairs : List MeldPair) (a b : Nat) : EffI :=
  .lookToken (meldPairFace pairs a b) fun
    | none => .prims 0 []
    | some face =>
      ReplGame.lookL (meldReceipts a b) fun
        | [permanent, component] => .seq (meldArrival a b) (meldStep permanent component face)
        | _ => .prims 0 []

theorem meldFromExile_ineligible (pairs : List MeldPair) (a b : Nat) (g : Game)
    (ineligible : meldPairFace pairs a b g = none) : (meldFromExile pairs a b).run g = g := by
  simp [meldFromExile, EffI.run, ineligible, runPrims]

theorem meldFromExile_same (pairs : List MeldPair) (id : Nat) (g : Game) :
    (meldFromExile pairs id id).run g = g := by
  apply meldFromExile_ineligible
  simp [meldPairFace]

/-! ## merge (731.2) -/

/-- the merge step: component x (already moved to the component zone) goes under (top = false) or on top
of permanent t; on top, t gets x's characteristics (731.2a, a copiable change kept apart in GO.cvo) and
the abilities of both (702.140e: keyword bits of each component); t stays the same object (731.2c) -/
def mergeH (t x : Nat) (top : Bool) (g : Game) (o : GO) : GO :=
  if o.p.id == t && onBf o then
    if top then
      match g.objs.find? (fun c => c.p.id == x && c.zone == .phased) with
      | some c => { o with cvo := some (o.cvo.getD o.p), p := wear { c.p with kw := c.p.kw ||| o.p.kw } o.p,
                           cmdr := o.cmdr <|> c.cmdr }
      | none => o
    else { o with cmdr := o.cmdr <|> ((g.objs.find? (fun c => c.p.id == x && c.zone == .phased)).bind (·.cmdr)) }
  else if o.p.id == x && o.zone == .phased then { o with partOf := some t } else o

theorem mergeH_kept (t x : Nat) (top : Bool) (g : Game) : Kept (mergeH t x top g) := fun o => by
  unfold mergeH; split
  · split
    · split
      · exact ⟨by simp [wear], rfl, rfl, rfl, by simp [wear]⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def mergeTopTag : Nat := 186

/-- The uppermost component has its own identity even though the
merged permanent keeps the original battlefield identity. -/
private def componentAfterStack (g : Game) (id : Nat) : Nat :=
  (g.evs.reverse.findSome? fun
    | .zone old fresh .stack .phased => if old = id then some fresh else none
    | _ => none).getD id

def mergeTopComponent (g : Game) (permanent : Nat) : Option GO :=
  ((g.ext mergeTopTag).find? (fun row => row.head? == some (permanent : Int))).bind fun row =>
    (row[1]?.bind fun id => objById g (componentAfterStack g id.toNat)).filter
      (fun o => o.partOf == some permanent && o.zone == .phased)

def mergedPermanentIsToken (g : Game) (permanent : GO) : Bool :=
  if onBf permanent then ((mergeTopComponent g permanent.p.id).map (·.token)).getD permanent.token
  else permanent.token

def recordMergedTop (t x : Nat) (g : Game) : Game :=
  { g with
    down := (g.down.filter (fun row => row.1 != t)) ++
      ((g.down.filter (fun row => row.1 == x)).map (fun row => (t, row.2)))
    ext := fun tag => if tag = mergeTopTag then
      [(t : Int), (x : Int)] :: (g.ext tag).filter (fun row => row.head? != some (t : Int))
      else g.ext tag }

theorem recordMergedTop_book (t x : Nat) : BookOnly (recordMergedTop t x) :=
  fun g => ⟨rfl, Nat.le_refl g.fresh, rfl, rfl, rfl⟩

private def mergeBook (t x : Nat) (top : Bool) (g : Game) : Game :=
  let moved := StickerComponent.merge .phased x t g
  if top && StickerComponent.canAdopt g .phased x t then recordMergedTop t x moved
  else moved

private theorem mergeBook_only (t x : Nat) (top : Bool) : BookOnly (mergeBook t x top) := by
  intro g
  have sticker := StickerComponent.merge_book .phased x t g
  unfold mergeBook
  dsimp only
  split <;> exact sticker

private theorem mergeBook_evs (t x : Nat) (top : Bool) (g : Game) :
    (mergeBook t x top g).evs = g.evs := by
  unfold mergeBook
  dsimp only
  split <;> exact StickerComponent.merge_evs .phased x t g

theorem merged_permanent_token_by_top (g : Game) (permanent component : GO)
    (onBattlefield : onBf permanent = true)
    (uppermost : mergeTopComponent g permanent.p.id = some component) :
    mergedPermanentIsToken g permanent = component.token := by
  simp [mergedPermanentIsToken, onBattlefield, uppermost]

def mergeStep (t x : Nat) (top : Bool) : EffI :=
  .gen (mergeH t x top) (mergeBook t x top) (mergeH_kept t x top)
    (mergeBook_only t x top)

/-- 731.2e: the face status on the battlefield follows a component
merged on top. Its original component record remains available. -/
theorem top_merge_face_status (t x : Nat) (g : Game)
    (legal : StickerComponent.canAdopt g .phased x t = true) :
    downNow ((mergeStep t x true).run g) t = downNow g x := by
  change downNow (mergeBook t x true g) t = downNow g x
  simp [mergeBook, recordMergedTop, StickerComponent.merge, StickerComponent.join, legal, downNow, List.any_append, List.any_filter, List.any_map,
    Function.comp_def]

theorem mergeStep_stickers (t x : Nat) (top : Bool) (g : Game)
    (legal : StickerComponent.canAdopt g .phased x t = true) :
    ((mergeStep t x top).run g).ext StickerTrace.tag =
      StickerComponent.mergeRows g x t :=
  by
    change (mergeBook t x top g).ext StickerTrace.tag = _
    have frame := StickerComponent.merge_rows .phased x t g legal
    have distinct : StickerTrace.tag ≠ mergeTopTag := by decide
    cases top <;> simpa [mergeBook, recordMergedTop, legal, distinct] using frame

/-- 731.2 / 731.2b / 731.2c: merging keeps the permanent the same object: no new object, no zone event,
every id and zone unchanged (it has not just entered, not just come under anyone's control) -/
theorem merge_same_object (t x : Nat) (top : Bool) (g : Game) :
    ((mergeStep t x top).run g).evs = g.evs ∧ g.fresh ≤ ((mergeStep t x top).run g).fresh ∧
      ((mergeStep t x top).run g).objs.map (fun o => (o.p.id, o.zone, o.p.ctrl)) = g.objs.map (fun o => (o.p.id, o.zone, o.p.ctrl)) := by
  refine ⟨mergeBook_evs t x top g, (mergeBook_only t x top g).2.1, ?_⟩
  show (g.objs.map (mergeH t x top g)).map _ = _
  simp only [List.map_map]; apply List.map_congr_left; intro o _
  have k := mergeH_kept t x top g o
  simp [Function.comp, k.1, k.2.1, k.2.2.2.2]

/-- 731.2a / 702.140e: merged on top, the permanent has the topmost component's characteristics, with the
abilities (keyword bits) of each component; its status (damage, counters, timestamp) stays its own -/
theorem merge_top (t x : Nat) (g : Game) (o c : GO) (ho : o ∈ g.objs) (hot : o.p.id = t) (hob : onBf o = true)
    (hc : g.objs.find? (fun c => c.p.id == x && c.zone == .phased) = some c) :
    ∃ y ∈ ((mergeStep t x true).run g).objs, y.p.id = t ∧ y.p.name = c.p.name ∧ y.p.ctype = c.p.ctype ∧
      y.p.kw = kwWear (c.p.kw ||| o.p.kw) o.p.kw ∧
      y.p.damage = o.p.damage ∧ y.p.ts = o.p.ts := by
  refine ⟨mergeH t x true g o, List.mem_map_of_mem ho, ?_⟩
  simp only [mergeH, hot, hob, beq_self_eq_true, Bool.and_self, if_true, hc]
  refine ⟨by simp [wear, hot], by simp [wear], by simp [wear], ?_, by simp [wear], by simp [wear]⟩
  simp [wear]

/-- 731.2 (under): merged under, the permanent keeps its own characteristics -/
theorem merge_under (t x : Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hot : o.p.id = t) (hob : onBf o = true) :
    ∃ y ∈ ((mergeStep t x false).run g).objs, y.p = o.p ∧ y.zone = o.zone :=
  ⟨mergeH t x false g o, List.mem_map_of_mem ho, by simp [mergeH, hot, hob], by simp [mergeH, hot, hob]⟩

/-- 903.3c: a single commander component gives the merged permanent its
designation whether the component goes above or below the existing permanent. -/
theorem merge_commander_component (t x : Nat) (top : Bool) (g : Game) (o c : GO)
    (ho : o ∈ g.objs) (hot : o.p.id = t) (hob : onBf o = true)
    (hc : g.objs.find? (fun c => c.p.id == x && c.zone == .phased) = some c) :
    ∃ y ∈ ((mergeStep t x top).run g).objs, y.p.id = t ∧
      y.zone = o.zone ∧ y.cmdr = (o.cmdr <|> c.cmdr) := by
  refine ⟨mergeH t x top g o, List.mem_map_of_mem ho, ?_⟩
  cases top <;> simp [mergeH, hot, hob, hc, wear]

private def mergeTokenExample : Game :=
  let face (id : Nat) : SB.Perm :=
    { id := id, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false, name := id }
  { objs := [
      { zone := .battlefield, token := false, p := face 1 },
      { zone := .phased, token := true, p := face 2 },
      { zone := .phased, token := false, p := face 3 }]
    pls := [], fresh := 4 }

example :
    let g := (mergeStep 1 2 true).run mergeTokenExample
    (objById g 1).map (mergedPermanentIsToken g) = some true := by decide

example :
    let g := (mergeStep 1 2 true).run mergeTokenExample
    let h := (mergeStep 1 3 false).run g
    (objById h 1).map (mergedPermanentIsToken h) = some true := by decide

example :
    let g := (mergeStep 1 2 true).run mergeTokenExample
    let h := (mergeStep 1 3 true).run g
    (objById h 1).map (mergedPermanentIsToken h) = some false := by decide

example :
    let g := { mergeTokenExample with down := [(2, (2, 2), 1)] }
    downNow ((mergeStep 1 2 true).run g) 1 = true := by decide

example :
    let g := { mergeTokenExample with down := [(1, (2, 2), 1)] }
    downNow ((mergeStep 1 2 true).run g) 1 = false := by decide

/-! ## components leave with their permanent (713.8, 731.3) -/

/-- 731.3c: track each card produced by the departure of one merged
permanent, using the component identities in the pre-departure state. -/
def mergedDepartureIds (before after : Game) (permanent : Nat) (destination : Zone) : List Nat :=
  let components := (before.objs.filter (fun o => o.partOf == some permanent)).map (·.p.id)
  (((after.evs.drop before.evs.length) ++ (after.sevs.drop before.sevs.length)).filterMap fun
    | .zone old fresh origin arrived =>
      if arrived == destination &&
          ((origin == .battlefield && old == permanent) ||
            (origin == .phased && components.contains old)) then some fresh else none
    | _ => none).eraseDups

theorem merged_departure_component_found (before after : Game) (permanent fresh : Nat)
    (destination : Zone) (component : GO) (member : component ∈ before.objs)
    (merged : component.partOf = some permanent)
    (departed : Event.zone component.p.id fresh .phased destination ∈ (after.evs.drop before.evs.length) ++ (after.sevs.drop before.sevs.length)) :
    fresh ∈ mergedDepartureIds before after permanent destination := by
  have componentId : component.p.id ∈
      (before.objs.filter (fun o => o.partOf == some permanent)).map (·.p.id) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨member, by simp [merged]⟩)
  unfold mergedDepartureIds
  apply List.mem_eraseDups.mpr
  exact List.mem_filterMap.mpr ⟨_, departed, by simp [componentId]⟩

theorem merged_departure_permanent_found (before after : Game) (permanent fresh : Nat)
    (destination : Zone)
    (departed : Event.zone permanent fresh .battlefield destination ∈ (after.evs.drop before.evs.length) ++ (after.sevs.drop before.sevs.length)) :
    fresh ∈ mergedDepartureIds before after permanent destination := by
  unfold mergedDepartureIds
  apply List.mem_eraseDups.mpr
  exact List.mem_filterMap.mpr ⟨_, departed, by simp⟩

example :
    let before := { mergeTokenExample with
      objs := mergeTokenExample.objs.map (fun o =>
        if o.p.id = 2 then { o with partOf := some 1 } else o) }
    let after := { before with
      evs := [.zone 1 4 .battlefield .exile]
      sevs := [.zone 2 5 .phased .exile, .zone 3 6 .phased .exile] }
    mergedDepartureIds before after 1 .exile = [4, 5] := by decide

/-- Replace the slots occupied by one group, preserving the position of
every other object. The caller supplies an exact permutation of the group. -/
private def fillDepartureSlots (ids : List Nat) : List GO → List GO → List GO
  | [], _ => []
  | o :: rest, ordered =>
    if ids.contains o.p.id then
      match ordered with
      | [] => o :: fillDepartureSlots ids rest []
      | next :: remaining => next :: fillDepartureSlots ids rest remaining
    else o :: fillDepartureSlots ids rest ordered

/-- 731.3a: apply the owner's choice to the objects produced by this
departure. Library order is recorded solely in the private pile. -/
def orderMergedPile (before after : Game) (permanent owner : Nat)
    (destination : Zone) (order : List Nat) : Option Game := do
  let root ← objById before permanent
  let ids := mergedDepartureIds before after permanent destination
  let cards := order.filterMap (objById after)
  if !(destination == .graveyard || destination == .library) ||
      root.owner != owner || !(before.objs.any (fun o => o.partOf == some permanent)) ||
      order.isEmpty || order.mergeSort (· ≤ ·) != ids.mergeSort (· ≤ ·) ||
      cards.length != order.length || !(cards.all (isZ destination owner)) then none
  else if destination == .library then
    some { after with objs := fillDepartureSlots ids after.objs cards }
  else
    let rows := order.zipIdx.map fun (id, position) =>
      [(id : Int), (before.fresh : Int), (position : Int)]
    some { after with ext := fun tag =>
      if tag = graveyardOrderTag then rows ++ after.ext tag else after.ext tag }

/-- 731.3b: the effects runner supplies the exiling player. Assign that
player's order to the clock slots already allocated to the exiled cards. -/
def orderMergedExile (before after : Game) (permanent exiler player : Nat)
    (order : List Nat) : Option Game := do
  let ids := mergedDepartureIds before after permanent .exile
  let cards := order.filterMap (objById after)
  if exiler != player || !(before.objs.any (fun o => o.partOf == some permanent)) ||
      order.isEmpty || order.mergeSort (· ≤ ·) != ids.mergeSort (· ≤ ·) ||
      cards.length != order.length || !(cards.all (fun o => o.zone == .exile)) then none
  else
    let slots := (cards.map (·.p.ts)).mergeSort (· ≤ ·)
    some { after with objs := after.objs.map (sbaTimestampObject (order.zip slots)) }

private def departureExample (destination : Zone) : Game × Game :=
  let before := { mergeTokenExample with
    objs := mergeTokenExample.objs.map (fun o =>
      if o.p.id = 2 then { o with partOf := some 1, token := false } else o) }
  let after := { before with
    objs := before.objs.map (fun o =>
      if o.p.id ≤ 2 then
        { o with
          zone := destination, partOf := none
          p := { o.p with id := o.p.id + 3, ts := o.p.id + 3 } }
      else o)
    evs := [.zone 1 4 .battlefield destination]
    sevs := [.zone 2 5 .phased destination] }
  (before, after)

example :
    let (before, after) := departureExample .library
    (orderMergedPile before after 1 0 .library [5, 4]).map
      (fun g => g.objs.map (·.p.id)) = some [5, 4, 3] := by
  simp [departureExample, orderMergedPile, orderMergedExile, mergedDepartureIds,
    List.mergeSort, List.merge, mergeTokenExample, objById, fillDepartureSlots,
    CR.Visibility.graveyardCards, CR.Visibility.graveyardBefore,
    CR.Visibility.graveyardPlacement, sbaTimestampObject, isZ, holderOf, List.lookup,
    show ([4, 5] : List Nat).eraseDups = [4, 5] by decide]

example :
    let (before, after) := departureExample .graveyard
    (orderMergedPile before after 1 0 .graveyard [5, 4]).map
      (fun g => (CR.Visibility.graveyardCards g 0).map (·.p.id)) = some [5, 4] := by
  simp [departureExample, orderMergedPile, orderMergedExile, mergedDepartureIds,
    List.mergeSort, List.merge, mergeTokenExample, objById, fillDepartureSlots,
    CR.Visibility.graveyardCards, CR.Visibility.graveyardBefore,
    CR.Visibility.graveyardPlacement, sbaTimestampObject, isZ, holderOf, List.lookup,
    show ([4, 5] : List Nat).eraseDups = [4, 5] by decide]

example :
    let (before, after) := departureExample .exile
    (orderMergedExile before after 1 1 1 [5, 4]).map
      (fun g => g.objs.map (fun o => (o.p.id, o.p.ts))) = some [(4, 5), (5, 4), (3, 0)] := by
  simp [departureExample, orderMergedPile, orderMergedExile, mergedDepartureIds,
    List.mergeSort, List.merge, mergeTokenExample, objById, fillDepartureSlots,
    CR.Visibility.graveyardCards, CR.Visibility.graveyardBefore,
    CR.Visibility.graveyardPlacement, sbaTimestampObject, isZ, holderOf, List.lookup,
    show ([4, 5] : List Nat).eraseDups = [4, 5] by decide]

example :
    let (before, after) := departureExample .exile
    (orderMergedExile before after 1 1 0 [5, 4]).isNone = true := by decide

/-- 731.3e: after a card-only replacement has been selected, a nontoken
merged permanent takes all components with it. For a token permanent,
only the physical cards use the replacement destination. -/
def cardOnlyMergedDestination (g : Game) (permanent component : GO)
    (ordinary replacement : Zone) : Zone :=
  if !mergedPermanentIsToken g permanent ||
      (!component.token && !component.copy && !component.emblem) then replacement else ordinary

/-- Include the battlefield identity and every physical component in the
routing plan. The battlefield identity may represent a physical token
even when the merged permanent's uppermost component is a card. -/
def cardOnlyMergedMove (g : Game) (id : Nat) (ordinary replacement : Zone) :
    List (Nat × Zone) :=
  match findBf g id with
  | none => []
  | some permanent =>
    let parts := g.objs.filter (fun o => o.partOf == some id && o.zone == .phased)
    (permanent :: parts).map fun o =>
      (o.p.id, cardOnlyMergedDestination g permanent o ordinary replacement)

theorem nontoken_merged_replaces_all (g : Game) (permanent component : GO)
    (ordinary replacement : Zone) (card : mergedPermanentIsToken g permanent = false) :
    cardOnlyMergedDestination g permanent component ordinary replacement = replacement := by
  simp [cardOnlyMergedDestination, card]

theorem token_merged_keeps_token_destination (g : Game) (permanent component : GO)
    (ordinary replacement : Zone) (token : mergedPermanentIsToken g permanent = true)
    (physical : component.token = true) :
    cardOnlyMergedDestination g permanent component ordinary replacement = ordinary := by
  simp [cardOnlyMergedDestination, token, physical]

example :
    let g := (mergeStep 1 2 true).run mergeTokenExample
    cardOnlyMergedMove g 1 .graveyard .exile = [(1, .exile), (2, .graveyard)] := by decide

example :
    let g := (mergeStep 1 2 false).run mergeTokenExample
    cardOnlyMergedMove g 1 .graveyard .exile = [(1, .exile), (2, .exile)] := by decide

/-- SCHEMA 713.8 / 731.3: once the permanent i a component belongs to has left the battlefield to zone z
(its zone event is in the game's history), the SBA round puts the component card into z as a new card
(owner's control, no longer a component), with its own zone event -/
theorem component_follows (g : Game) (o : GO) (i : Nat) (z : Zone) (ho : o ∈ g.objs) (hz : o.zone = .phased)
    (hc : ceases o = false) (hp : o.partOf = some i) (hd : partDestOf g i = some (zcode z)) (hzb : z ≠ .battlefield) (hzs : z ≠ .stack) (hzo : z ≠ .outside) (hzp : z ≠ .phased) :
    Gm.act (bfView g) o = some { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn } ∧
      Gm.applies g = true ∧
      ∃ n, Event.zone o.p.id n .phased z ∈ (Gm.run (bfView g) g.fresh g.objs).2.1 := by
  have hb : onBf o = false := by simp [onBf, hz]
  have hpd : pdest (bfView g) o = some z := by
    simp [pdest, hz, hp, bfView, partDestNow, hd, hzb, hzs, hzo]
  have ha : Gm.act (bfView g) o = some { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn } := by
    simp [Gm.act, hb, ceasesOn, hc, hpd]
  refine ⟨ha, ?_, ?_⟩
  · unfold Gm.applies; simp only [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨o, ho, by simp [partGo, hb, hpd]⟩)
  · obtain ⟨n, hn⟩ := run_event (bfView g) g.fresh g.objs o _ ho ha (by rw [hz]; exact hzp)
    rw [hz] at hn; exact ⟨n, hn⟩

/-- THEOREM (713.8, 731.3, R11: in the SAME SBA round): a component of a permanent that leaves the battlefield in
this round (dyingCode: the zone the round puts it into) goes to that zone in the same round, as its own zone event -/
theorem component_same_round (g : Game) (o h : GO) (i : Nat) (z : Zone) (ho : o ∈ g.objs) (hz : o.zone = .phased)
    (hc : ceases o = false) (hp : o.partOf = some i) (hnd : partDestOf g i = none)
    (hh : g.objs.find? (fun x => x.p.id == i && onBf x) = some h) (hd : dyingCode (bfViewB g) h = some (zcode z))
    (hzb : z ≠ .battlefield) (hzs : z ≠ .stack) (hzo : z ≠ .outside) :
    Gm.act (bfView g) o = some { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn } := by
  have hb : onBf o = false := by simp [onBf, hz]
  have hpd : pdest (bfView g) o = some z := by
    simp [pdest, hz, hp, bfView, partDestNow, hnd, hh, hd, hzb, hzs, hzo]
  simp [Gm.act, hb, ceasesOn, hc, hpd]

/-- where the permanent went is read from its own zone event (moves by effects, SBA moves) -/
theorem dest_of_event (g : Game) (i n : Nat) (z : Zone) (h : g.evs = [.zone i n .battlefield z]) (hs : g.sevs = []) :
    partDestOf g i = some (zcode z) := by
  simp [partDestOf, h, hs]

/-! ## regeneration in the SBA round (701.19a, 614.8 on 704.5g/h) -/

/-- SCHEMA 701.19a / 614.8 / 701.8b (R7: through the one step): a permanent the SBA round would destroy
only because of its damage (lethal damage or deathtouch) whose destruction event the one step turns into
regeneration by its own shield (outcome code 1, SB.G.dout from ReplGame.replG on the game's rows) is
regenerated instead: it stays on the battlefield (same object), all damage and the deathtouch mark are
removed, it is tapped, one shield made this turn is used -/
theorem sba_regenerates (g : Game) (o : GO) (hb : onBf o = true) (hd : SB.dies (bfView g) o.p = true)
    (hr : (bfView g).dout o.p.id = 1) (hn : SB.dies (bfView g) { o.p with damage := 0, dt := false } = false) :
    Gm.act (bfView g) o = some { o with rgn := o.rgn.erase g.cleanups, p := { o.p with damage := 0, dt := false, tapped := true } } := by
  have hdo : dmgOnly (bfView g) o = true := by simp [dmgOnly, hn]
  simp only [Gm.act, hb, hd, hr, hdo, if_true]; rfl

/-- 701.8b / 704.5f: what is not destruction is not regenerated: a permanent that would die even without
its damage (zero toughness, legend rule, ...) goes to the zone of its SBA event's outcome (614.6 rows) -/
theorem sba_not_destruction (g : Game) (o : GO) (hb : onBf o = true) (hd : SB.dies (bfView g) o.p = true)
    (hn : SB.dies (bfView g) { o.p with damage := 0, dt := false } = true) :
    Gm.act (bfView g) o = some { o with zone := sbaZ o ((bfView g).dout o.p.id), cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn } := by
  have hdo : dmgOnly (bfView g) o = false := by simp [dmgOnly, hn]
  unfold Gm.act; rw [if_pos hb, if_pos hd]; simp [hdo]

end CR.CovW1b_K14
