import CR.TypedGame
import CR.GameTurn
import CR.LinkedLoop
import CR.ReplStack
/-!
# GAPS 135: 701.72a assimilate as two indefinite continuous effects
"To assimilate a permanent, gain control of it and put a +1/+1 counter on it. It becomes a Borg
artifact creature." No layer or duration is stated, so (611.2a, own call in HOLES-FILLED.md):

* layer 2 (613.1b): the core `EffI.control`, which now also records `(t, pl, .game)` in
  `Game.ctleffs`, the game's control-changing effects in timestamp order;
* a +1/+1 counter (122.1);
* layer 4 (613.1d): the core `EffI.typeC` with duration "game" (not eot): it is also an artifact
  and a creature, LOSES ITS OTHER CREATURE TYPES and is a Borg; other card types, supertypes and
  subtypes stay (Gatherer ruling: an assimilated Dryad Arbor is an Artifact Land Creature -
  Forest Borg). The general "removes subtypes first" part is `TEff.drop`.

Both last as long as the object exists: leaving the battlefield gives a new object id (400.7),
so the records (keyed by id) no longer apply. Every whole-game theorem covers `assim`: it is
built only from core constructors.
-/
namespace CR.Assimilate
open CR CR.Gm CR.GameValid CR.SB

/-- 613.1b + 613.7: layer 2 = the loop's live reading Game.ctlLive (newest running control
effect naming a player in the game, else the base controller) -/
abbrev ctlL (g : Game) (o : GO) : Nat := ctlLive g o

/-- the creature subtypes (by 205.3 typeOf) -/
def creSub (typeOf : Nat → Option Nat) (st : Nat) : Bool := typeOf st == some CT.creature

private def borgType (typeOf : Nat → Option Nat) (borg target : Nat) : EffI :=
  .typeC target false (2 ^ CT.artifact) true [borg] false none (creSub typeOf)

/-- 701.72a: player pl assimilates permanent t (source src); `borg` = the Borg subtype id -/
def assim (typeOf : Nat → Option Nat) (borg src t pl : Nat) : EffI :=
  .seq (.control t pl)
    (.seq (.prims src [.plus t 1])
      (borgType typeOf borg t))

/-- the layer-4 record assimilate adds -/
def assimTE (typeOf : Nat → Option Nat) (borg t : Nat) : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool) :=
  (t, false, 2 ^ CT.artifact, true, [borg], false, creSub typeOf)

theorem prim_effs (src) (g : Game) (p : Prim) : (prim src g p).ctleffs = g.ctleffs ∧ (prim src g p).teffs = g.teffs := by
  cases p <;> simp only [prim] <;> (try split) <;> first | exact ⟨rfl, rfl⟩ | simp

theorem runPrims_effs (src) (ps : List Prim) : ∀ g : Game, (runPrims src g ps).ctleffs = g.ctleffs ∧ (runPrims src g ps).teffs = g.teffs := by
  induction ps with
  | nil => intro g; exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    intro g
    have h1 := ih (prim src g p); have h2 := prim_effs src g p
    exact ⟨(h1.1.trans h2.1), (h1.2.trans h2.2)⟩

/-- THEOREM (what assimilate records): exactly one layer-2 entry (duration game) and one layer-4
entry (not until end of turn) -/
theorem assim_records (typeOf borg src t pl) (g : Game) (hl : liveP g pl = true)
    (active : phasedEffectTarget g t = false) :
    ((assim typeOf borg src t pl).run g).ctleffs = g.ctleffs ++ [(t, pl, .game)] ∧
    ((assim typeOf borg src t pl).run g).teffs = g.teffs ++ [assimTE typeOf borg t] := by
  let changed := (EffI.control t pl).run g
  let after := runPrims src changed [.plus t 1]
  have ids : changed.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) := by
    simp [changed, EffI.run, hl, active]
    exact onObj_ids _ _ _ (fun o => ⟨gainCtl_id _ _, rfl⟩)
  have unphased : phasedEffectTarget after t = false := by
    unfold phasedEffectTarget
    rw [(runPrims_keeps_ids _ _ _).1, ids]
    exact active
  have its := runPrims_effs src [.plus t 1] changed
  change after.ctleffs = _ ∧ (if phasedEffectTarget after t then after.teffs else after.teffs ++ _) = _
  rw [unphased, show after.ctleffs = changed.ctleffs from its.1, show after.teffs = changed.teffs from its.2]
  simp [changed, EffI.run, hl, active, onObj, assimTE]

/-! ## layer 2 -/

theorem ctlL_last (g : Game) (o : GO) (pre post : List (Nat × Nat × DDur)) (pl : Nat) (d : DDur)
    (hc : g.ctleffs = pre ++ [(o.p.id, pl, d)] ++ post) (hd : DDur.on g d = true)
    (hp : ∀ e ∈ post, e.1 ≠ o.p.id) (hi : ctlIn g pl = true) (hs : lsAllC g = []) : ctlL g o = pl := by
  have : post.filter (fun e => e.1 == o.p.id && ctlIn g e.2.1) = [] :=
    List.filter_eq_nil_iff.2 (fun e he => by simp [hp e he])
  rw [ctlL, ctlLive_old g o hs]; simp [ctlOld, hc, List.filter_append, this, hd, hi]

/-- THEOREM (701.72a + 611.2a): in EVERY later state whose control records extend these with
effects on other objects only (o keeps its id = it stayed on the battlefield, 400.7), o is
controlled by the assimilator -/
theorem assim_controls (typeOf borg src pl) (g g' : Game) (o : GO) (post : List (Nat × Nat × DDur))
    (hc : g'.ctleffs = ((assim typeOf borg src o.p.id pl).run g).ctleffs ++ post)
    (hp : ∀ e ∈ post, e.1 ≠ o.p.id) (hi : ctlIn g' pl = true) (hl : liveP g pl = true)
    (active : phasedEffectTarget g o.p.id = false) (hs : lsAllC g' = []) : ctlL g' o = pl := by
  rw [(assim_records typeOf borg src o.p.id pl g hl active).1] at hc
  exact ctlL_last g' o g.ctleffs post pl .game hc rfl hp hi hs

/-- THEOREM (613.7 timestamps): a later control effect on o overrides assimilate (or any
earlier one) while its duration runs -/
theorem later_control_wins (g : Game) (o : GO) (pl : Nat) (d : DDur) (hd : DDur.on { g with ctleffs := g.ctleffs ++ [(o.p.id, pl, d)] } d = true)
    (hi : ctlIn g pl = true) (hs : lsAllC g = []) :
    ctlL { g with ctleffs := g.ctleffs ++ [(o.p.id, pl, d)] } o = pl :=
  ctlL_last _ o g.ctleffs [] pl d (by simp) hd (by simp) hi hs

/-- THEOREM (613.7 via the core effect): a later `EffI.control` on o, e.g. after assimilate,
decides o's controller -/
theorem control_overrides (g : Game) (o : GO) (pl : Nat) (hl : liveP g pl = true)
    (active : phasedEffectTarget g o.p.id = false) (hi : ctlIn ((EffI.control o.p.id pl).run g) pl = true)
    (hs : lsAllC ((EffI.control o.p.id pl).run g) = []) :
    ctlL ((EffI.control o.p.id pl).run g) o = pl :=
  ctlL_last _ o g.ctleffs [] pl .game (by simp [EffI.run, hl, active]) rfl (by simp) hi hs

/-- cleanup (514.2) ends only "until end of turn" control effects; duration game stays -/
theorem cleanup_ctl (g : Game) : (cleanupG g).ctleffs = g.ctleffs.filter (fun c => !c.2.2.isEot) := rfl

theorem cleanup_keeps_game (g : Game) (t pl : Nat) (h : (t, pl, DDur.game) ∈ g.ctleffs) :
    (t, pl, DDur.game) ∈ (cleanupG g).ctleffs := by
  rw [cleanup_ctl]; exact List.mem_filter.2 ⟨h, rfl⟩

/-- 514.2: an until-end-of-turn control effect is gone after cleanup -/
theorem cleanup_ends_eot (g : Game) (e) (h : e ∈ (cleanupG g).ctleffs) : e.2.2.isEot = false := by
  rw [cleanup_ctl] at h; simpa using (List.mem_filter.1 h).2

/-- 611.2b (round 4): a "for as long as" control effect whose condition fails is ENDED by the loop (trigC applies
GameValidAll.phEnd after every move): the game after the ending is the game without it -/
theorem while_ends (g : Game) (o : GO) (pre : List (Nat × Nat × DDur)) (pl : Nat) (c : List GO → List Pl → Bool)
    (hc : g.ctleffs = pre ++ [(o.p.id, pl, .while c)]) (hf : c (liveObjs g) g.pls = false) :
    ctlLive (GameValidAll.phEnd g) o = ctlLive (GameValidAll.phEnd { g with ctleffs := pre }) o := by
  have : GameValidAll.phEnd g = GameValidAll.phEnd { g with ctleffs := pre } := by
    have hf' : c (List.filter (fun x => x.zone != Zone.phased) g.objs) g.pls = false := hf
    have hk : List.filter (KE.alive { g with ctleffs := pre }) g.kweffs = List.filter (KE.alive g) g.kweffs := rfl
    unfold GameValidAll.phEnd; rw [hc, hk]; simp [List.filter_append, DDur.on, liveObjs, hf']
  rw [this]
/-- 613.1b: the layer-2 sync writes the live controller into every permanent -/
theorem ctlO_ctrl (g : Game) (o : GO) (h : o.zone = .battlefield) : (ctlO g o).p.ctrl = ctlLive g o := by
  unfold ctlO; rw [if_pos (by simp [h])]; dsimp only; split <;> rfl

/-! ## layer 4 -/

theorem tyD_tail (base) (pre post : List TEff) (e : TEff) (g : Game) (o : GO) (he : e.id = o.p.id)
    (hp : ∀ x ∈ post, x.id ≠ o.p.id) :
    tyD base (pre ++ [e] ++ post) g o = applyT e (tyD base pre g o) := by
  simp only [tyD, List.foldl_append, List.foldl_cons, List.foldl_nil, he, if_true]
  generalize applyT e _ = v
  induction post generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, if_neg (hp x (by simp))]
    exact ih (fun y hy => hp y (by simp [hy])) v

/-- THEOREM (701.72a + ruling): while no later type effect names o, o is an artifact creature
whose only creature subtype from before is gone: its subtypes are the earlier ones that are not
creature types, then Borg -/
theorem assim_types (typeOf borg base) (g' : Game) (o : GO) (pre post : List _)
    (ht : g'.teffs = pre ++ [assimTE typeOf borg o.p.id] ++ post)
    (hp : ∀ x ∈ post, x.1 ≠ o.p.id) (hA : apTE g' = []) (hX : impE base g' o = []) (hR : rowsT g' = [])
    (shown : blankCommandCard g' o = false) :
    let v := tyG base g' o
    let w := tyD base (pre.map teOf) g' (keyT g' o)
    v.ctype = w.ctype ||| 2 ^ CT.artifact ∧ v.cre = true ∧
    v.subs = w.subs.filter (fun x => !creSub typeOf x) ++ [borg] := by
  simp only [tyG_old base g' o hR shown]
  simp only [tyOld, impE_keyT_nil base g' o hX, hA, List.nil_append, ht, List.map_append, List.map_cons, List.map_nil]
  rw [tyD_tail base _ _ _ _ _ rfl (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hp y hy)]
  simp [applyT, teOf, assimTE]

theorem assim_borg (typeOf borg base) (g' : Game) (o : GO) (pre post : List _)
    (ht : g'.teffs = pre ++ [assimTE typeOf borg o.p.id] ++ post)
    (hp : ∀ x ∈ post, x.1 ≠ o.p.id) (hA : apTE g' = []) (hX : impE base g' o = []) (hR : rowsT g' = [])
    (shown : blankCommandCard g' o = false) :
    borg ∈ (tyG base g' o).subs ∧ (tyG base g' o).cre = true ∧ (tyG base g' o).ctype.testBit CT.artifact = true := by
  obtain ⟨h1, h2, h3⟩ := assim_types typeOf borg base g' o pre post ht hp hA hX hR shown
  refine ⟨by rw [h3]; simp, h2, ?_⟩
  rw [h1, Nat.testBit_or]; simp [Nat.testBit_two_pow_self]

/-- THEOREM (611.2a: no end at cleanup): cleanup keeps the assimilate layout, so the type facts
hold in every later turn too -/
theorem cleanup_keeps_assim (typeOf borg t) (g : Game) (pre post : List _)
    (ht : g.teffs = pre ++ [assimTE typeOf borg t] ++ post) (hp : ∀ x ∈ post, x.1 ≠ t) :
    ∃ pre' post', (cleanupG g).teffs = pre' ++ [assimTE typeOf borg t] ++ post' ∧ ∀ x ∈ post', x.1 ≠ t := by
  refine ⟨pre.filter (fun t => !t.2.2.2.2.2.1), post.filter (fun t => !t.2.2.2.2.2.1), ?_, ?_⟩
  · simp [cleanupG, ht, List.filter_append, assimTE]
  · intro x hx; exact hp x ((List.mem_filter.1 hx).1)

/-- THEOREM: right after assimilate, both facts hold -/
theorem assim_now (typeOf borg base src pl) (g : Game) (o : GO) (hl : liveP g pl = true)
    (active : phasedEffectTarget g o.p.id = false)
    (hi : ctlIn ((assim typeOf borg src o.p.id pl).run g) pl = true)
    (hA : apTE ((assim typeOf borg src o.p.id pl).run g) = []) (hX : impE base ((assim typeOf borg src o.p.id pl).run g) o = []) (hR : rowsT ((assim typeOf borg src o.p.id pl).run g) = [])
    (hs : lsAllC ((assim typeOf borg src o.p.id pl).run g) = [])
    (shown : blankCommandCard ((assim typeOf borg src o.p.id pl).run g) o = false) :
    ctlL ((assim typeOf borg src o.p.id pl).run g) o = pl ∧
    borg ∈ (tyG base ((assim typeOf borg src o.p.id pl).run g) o).subs ∧
    (tyG base ((assim typeOf borg src o.p.id pl).run g) o).cre = true :=
  ⟨assim_controls typeOf borg src pl g _ o [] (by simp) (by simp) hi hl active hs,
   (assim_borg typeOf borg base _ o g.teffs [] (by simp [(assim_records typeOf borg src o.p.id pl g hl active).2]) (by simp) hA hX hR shown).1,
   (assim_borg typeOf borg base _ o g.teffs [] (by simp [(assim_records typeOf borg src o.p.id pl g hl active).2]) (by simp) hA hX hR shown).2.1⟩

/-! ## 701.72c: permanents assimilated by a linked ability -/

private def availablePermanent (g : Game) (target : Nat) : Bool :=
  (findBf g target).isSome && !isOut g target

/-- The first ability records a battlefield object under its own pair.
The counter may be replaced, but the object was still assimilated. -/
def assimLinked (typeOf : Nat → Option Nat) (borg source target player : Nat)
    (pair : Linked.Pair) : EffI :=
  .look (fun g => if availablePermanent g target && liveP g player then 1 else 0) fun valid =>
    if valid = 1 then
      .seq (assim typeOf borg source target player) (LinkedLoop.record source pair target)
    else .prims 0 []

/-- The second ability sees only current permanents with the recorded
identities, in first-recorded order and with repeated assimilations folded together. -/
def assimilatedWith (g : Game) (source : Nat) (pair : Linked.Pair) : List Nat :=
  ((LinkedLoop.refsG source pair g).filter (availablePermanent g)).eraseDups

theorem assimLinked_record (typeOf borg source target player pair) (g : Game)
    (onField : (findBf g target).isSome = true) (phasedIn : isOut g target = false)
    (live : liveP g player = true) :
    LinkedLoop.refsG source pair ((assimLinked typeOf borg source target player pair).run g) =
      LinkedLoop.refsG source pair ((assim typeOf borg source target player).run g) ++ [target] := by
  simp [assimLinked, availablePermanent, EffI.run, onField, phasedIn, live, LinkedLoop.refers_after_record]

theorem assimilatedWith_battlefield (g : Game) (source : Nat) (pair : Linked.Pair) (target : Nat)
    (mem : target ∈ assimilatedWith g source pair) :
    target ∈ LinkedLoop.refsG source pair g ∧ (findBf g target).isSome = true ∧ isOut g target = false := by
  simpa [assimilatedWith, availablePermanent, List.mem_filter] using mem

/-! ## Assimilating a card from another zone -/

private def entryCounterForNext : EffI :=
  .book (fun g => ReplStack.hookG g g.fresh { p1 := 1 })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def clearEntryCounter (row id : Nat) : EffI :=
  let clear (g : Game) (tag : Nat) :=
    let rows := g.ext tag
    if tag == entTag && rows[row]? == some [(id : Int), 0, 1, 0, 0] then
      rows.take row ++ rows.drop (row + 1)
    else rows
  .book (fun g => { g with ext := clear g }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def moveUnder (target player : Nat) : EffI :=
  let move := EffI.move target .battlefield
  .look (fun g =>
    let enters := (objById g target).any fun o =>
      ReplGame.moveDest g target o.zone .battlefield == some .battlefield
    if enters then 1 else 0) fun enters =>
      if enters = 1 then .under move player else move

private def eligibleCard (g : Game) (target player : Nat) : Bool :=
  liveP g player && (objById g target).any fun o =>
    !o.token && o.zone != .battlefield && o.zone != .phased && o.zone != .stack && !isOut g target &&
      canMoveCard .battlefield o

/-- 701.72b/c: set the entry counter before proposing the move. A prevented
or redirected move creates no battlefield link. The entering card's type and
base control are installed on its new battlefield identity. -/
def assimCard (typeOf : Nat → Option Nat) (borg target player source : Nat)
    (pair : Linked.Pair) : EffI :=
  .look (fun g => if eligibleCard g target player then 1 else 0) fun eligible =>
    if eligible = 1 then
      .look (fun g => (g.ext entTag).length) fun row =>
        .bind (.seq entryCounterForNext (moveUnder target player)) fun id =>
          .seq (clearEntryCounter row id) (.look (fun g => if (findBf g id).isSome then 1 else 0) fun entered =>
            if entered = 1 then
              .seq (borgType typeOf borg id) (LinkedLoop.record source pair id)
            else .prims 0 [])
    else .prims 0 []

theorem assimCard_ineligible (typeOf borg target player source pair) (g : Game)
    (invalid : eligibleCard g target player = false) :
    (assimCard typeOf borg target player source pair).run g = g := by
  simp [assimCard, EffI.run, invalid, runPrims]

end CR.Assimilate
