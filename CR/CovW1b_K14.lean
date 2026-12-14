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

def mergeStep (t x : Nat) (top : Bool) : EffI :=
  .gen (mergeH t x top) (StickerComponent.merge .phased x t) (mergeH_kept t x top)
    (StickerComponent.merge_book .phased x t)

theorem mergeStep_stickers (t x : Nat) (top : Bool) (g : Game)
    (legal : StickerComponent.canAdopt g .phased x t = true) :
    ((mergeStep t x top).run g).ext StickerTrace.tag =
      StickerComponent.mergeRows g x t :=
  StickerComponent.merge_rows _ _ _ _ legal

/-- 731.2 / 731.2b / 731.2c: merging keeps the permanent the same object: no new object, no zone event,
every id and zone unchanged (it has not just entered, not just come under anyone's control) -/
theorem merge_same_object (t x : Nat) (top : Bool) (g : Game) :
    ((mergeStep t x top).run g).evs = g.evs ∧ g.fresh ≤ ((mergeStep t x top).run g).fresh ∧
      ((mergeStep t x top).run g).objs.map (fun o => (o.p.id, o.zone, o.p.ctrl)) = g.objs.map (fun o => (o.p.id, o.zone, o.p.ctrl)) := by
  refine ⟨StickerComponent.merge_evs _ _ _ _, (StickerComponent.merge_book .phased x t g).2.1, ?_⟩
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

/-! ## components leave with their permanent (713.8, 731.3) -/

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
    simp [Gm.act, hb, hc, hpd]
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
  simp [Gm.act, hb, hc, hpd]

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
