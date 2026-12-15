import CR.ZoneFind
import CR.CZDeck
import CR.KwTrigGen
import CR.CovW3_K15
import CR.SpecialLater
/-!
# W4 K34 Planechase / Archenemy on the command-zone deck mechanism (CR/CZDeck) and the W4 hub
(special actions with events/die rolls/face-down record and empty-stack timing; the variant turn-based
action Rules.tba)
-/
namespace CR.CovW4_K34
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CZDeck

/-! ## the record algebra (used below) -/

theorem deck_turnUp (k pl i : Nat) (r : List Nat) (g : Game) (h : deck g k pl = i :: r) :
    deck (CZDeck.turnUp k pl g) k pl = r ∧ ups (CZDeck.turnUp k pl g) k pl = ups g k pl ++ [i] ∧
    (CZDeck.turnUp k pl g).down = g.down.filter (·.1 != i) ∧
    (CZDeck.turnUp k pl g).evs = g.evs ++ [Event.ext evTag [(k : Int), (pl : Int), (i : Int)]] := by
  unfold CZDeck.turnUp; rw [h]
  refine ⟨?_, ?_, rfl, rfl⟩
  · show getL deckTag k pl (setL upTag k pl _ (setL deckTag k pl r g.ext)) = r
    rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL]
  · show getL upTag k pl (setL upTag k pl _ _) = _
    rw [getL_setL]

theorem turnUp_other (k pl k' pl' : Nat) (g : Game) (hne : ¬ (k = k' ∧ pl = pl')) :
    deck (CZDeck.turnUp k pl g) k' pl' = deck g k' pl' ∧ ups (CZDeck.turnUp k pl g) k' pl' = ups g k' pl' := by
  unfold CZDeck.turnUp; split
  · exact ⟨rfl, rfl⟩
  · constructor
    · show getL deckTag k' pl' (setL upTag k pl _ (setL deckTag k pl _ g.ext)) = getL deckTag k' pl' g.ext
      rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL_key _ _ _ _ _ _ _ hne]
    · show getL upTag k' pl' (setL upTag k pl _ (setL deckTag k pl _ g.ext)) = getL upTag k' pl' g.ext
      rw [getL_setL_key _ _ _ _ _ _ _ hne, getL_setL_tag _ _ _ _ _ _ _ _ (by decide)]

theorem bottomAll_self (k pl : Nat) (g : Game) :
    deck (bottomAll k pl g) k pl = deck g k pl ++ ups g k pl ∧ ups (bottomAll k pl g) k pl = [] := by
  constructor
  · show getL deckTag k pl (setL deckTag k pl _ (setL upTag k pl [] g.ext)) = _
    rw [getL_setL]
  · show getL upTag k pl (setL deckTag k pl _ (setL upTag k pl [] g.ext)) = []
    rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL]

theorem bottomAll_other (k pl k' pl' : Nat) (g : Game) (hne : ¬ (k = k' ∧ pl = pl')) :
    deck (bottomAll k pl g) k' pl' = deck g k' pl' ∧ ups (bottomAll k pl g) k' pl' = ups g k' pl' := by
  constructor
  · show getL deckTag k' pl' (setL deckTag k pl _ (setL upTag k pl [] g.ext)) = _
    rw [getL_setL_key _ _ _ _ _ _ _ hne, getL_setL_tag _ _ _ _ _ _ _ _ (by decide)]; rfl
  · show getL upTag k' pl' (setL deckTag k pl _ (setL upTag k pl [] g.ext)) = _
    rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL_key _ _ _ _ _ _ _ hne]; rfl

/-- folding bottomAll over seats: a listed seat ends with no face-up card and its old face-up cards on
the bottom of its deck; an unlisted seat is untouched -/
theorem fold_bottom (k q : Nat) : ∀ (l : List Nat) (g : Game), l.Nodup →
    (q ∈ l → deck (l.foldl (fun g pl => bottomAll k pl g) g) k q = deck g k q ++ ups g k q ∧
              ups (l.foldl (fun g pl => bottomAll k pl g) g) k q = []) ∧
    (q ∉ l → deck (l.foldl (fun g pl => bottomAll k pl g) g) k q = deck g k q ∧
              ups (l.foldl (fun g pl => bottomAll k pl g) g) k q = ups g k q)
  | [], g, _ => ⟨fun h => absurd h List.not_mem_nil, fun _ => ⟨rfl, rfl⟩⟩
  | x :: t, g, hn => by
    have hx : x ∉ t := (List.nodup_cons.mp hn).1
    have ih := fold_bottom k q t (bottomAll k x g) (List.nodup_cons.mp hn).2
    simp only [List.foldl_cons]
    by_cases hq : q = x
    · subst hq
      have b := bottomAll_self k q g
      refine ⟨fun _ => ?_, fun h => absurd List.mem_cons_self h⟩
      rw [(ih.2 hx).1, (ih.2 hx).2, b.1, b.2]; exact ⟨rfl, rfl⟩
    · have b := bottomAll_other k x k q g (fun h => hq h.2.symm)
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have ht : q ∈ t := by simpa [hq] using hm
        rw [(ih.1 ht).1, (ih.1 ht).2, b.1, b.2]; exact ⟨rfl, rfl⟩
      · have ht : q ∉ t := fun h => hm (List.mem_cons_of_mem _ h)
        rw [(ih.2 ht).1, (ih.2 ht).2, b.1, b.2]; exact ⟨rfl, rfl⟩

/-! ## 701.31 / 901.11 planeswalking -/

/-- THEOREM (701.31b, 901.11, 901.11b, 901.11c, 701.31d): when pl (a seat) planeswalks, every face-up
plane and phenomenon of every seat (however many there are) goes to the bottom of its owner's planar deck,
in order, then the top card of pl's planar deck is the one face-up planar card: it leaves pl's deck, is no
longer face down (its abilities function, 901.7), and the move is logged as pl planeswalking to it -/
theorem planeswalk_spec (pl : Nat) (g : Game) (hslot : planarDeckSlot g pl < g.pls.length) (i : Nat) (r : List Nat)
    (ht : planarDeckFor g pl ++ ups g kPlanar (planarDeckSlot g pl) = i :: r) :
    let slot := planarDeckSlot g pl
    ups (planeswalk pl g) kPlanar slot = [i] ∧ deck (planeswalk pl g) kPlanar slot = r ∧
    (∀ q, q < g.pls.length → q ≠ slot → ups (planeswalk pl g) kPlanar q = [] ∧
        deck (planeswalk pl g) kPlanar q = deck g kPlanar q ++ ups g kPlanar q) ∧
    (planeswalk pl g).evs.getLast? = some (Event.ext evTag [(kPlanar : Int), (pl : Int), (i : Int)]) ∧
    (planeswalk pl g).objs = g.objs.map (planeswalkH pl g) := by
  let slot := planarDeckSlot g pl
  let bottomed := planarBottomed pl g
  have fb := fun q => fold_bottom kPlanar q (List.range g.pls.length) g (List.nodup_range)
  have hb : deck bottomed kPlanar slot = i :: r := ((fb slot).1 (List.mem_range.mpr hslot)).1.trans ht
  have hu : ups bottomed kPlanar slot = [] := ((fb slot).1 (List.mem_range.mpr hslot)).2
  have event : planeswalk pl g =
      expirePlanarLayers { CZDeck.turnUp kPlanar slot bottomed with
        evs := bottomed.evs ++ [Event.ext evTag [(kPlanar : Int), (pl : Int), (i : Int)]] } := by
    unfold planeswalk turnPlanarUp
    dsimp only
    rw [show deck (planarBottomed pl g) kPlanar (planarDeckSlot g pl) = i :: r from hb]
  have up := deck_turnUp kPlanar slot i r bottomed hb
  have objs := planeswalk_objs pl g
  dsimp only
  rw [event]
  simp only [expirePlanarLayers_deck, expirePlanarLayers_ups, expirePlanarLayers_events]
  refine ⟨?_, up.1, ?_, by simp, event ▸ objs⟩
  · exact up.2.1.trans (by rw [hu]; rfl)
  · intro q hq hne
    have other := turnUp_other kPlanar slot kPlanar q bottomed (fun h => hne h.2.symm)
    exact ⟨other.2.trans ((fb q).1 (List.mem_range.mpr hq)).2,
      other.1.trans ((fb q).1 (List.mem_range.mpr hq)).1⟩

/-- 901.15c: every player uses the configured communal deck. -/
theorem planarDeckFor_shared (g : Game) (player slot : Nat) (hslot : slot < g.pls.length) :
    planarDeckFor (withSharedPlanarDeck g slot) player = deck (withSharedPlanarDeck g slot) kPlanar slot := by
  simp [planarDeckFor, planarDeckSlot, withSharedPlanarDeck, sharedPlanarSlot, hslot]

/-- All prior events and the departures from each visited owner's face-up
planar cards are preserved across the bottoming step. -/
theorem fold_bottom_events (kind : Nat) (seats : List Nat) (g : Game) :
    (∀ e ∈ g.evs, e ∈ (seats.foldl (fun state pl => bottomAll kind pl state) g).evs) ∧
    (∀ owner ∈ seats, ∀ id ∈ ups g kind owner,
      Event.ext botTag [(kind : Int), (owner : Int), (id : Int)] ∈
        (seats.foldl (fun state pl => bottomAll kind pl state) g).evs) := by
  induction seats generalizing g with
  | nil => simp
  | cons seat more ih =>
    simp only [List.foldl_cons]
    obtain ⟨keep, away⟩ := ih (bottomAll kind seat g)
    constructor
    · intro event he
      exact keep event (List.mem_append_left _ he)
    · intro owner howner id hid
      rcases List.mem_cons.mp howner with rfl | hm
      · exact keep _ (List.mem_append_right _ (List.mem_map.mpr ⟨id, hid, rfl⟩))
      · by_cases he : owner = seat
        · subst owner
          exact keep _ (List.mem_append_right _ (List.mem_map.mpr ⟨id, hid, rfl⟩))
        · have unchanged := (bottomAll_other kind seat kind owner g (fun h => he h.2.symm)).2
          exact away owner hm id (unchanged.symm ▸ hid)

/-- 701.31d / 901.11b-c: a planeswalk records the departure from every
face-up planar card, including when several owners have planes face up. -/
theorem planeswalk_away_event (player owner id : Nat) (g : Game)
    (howner : owner < g.pls.length) (hid : id ∈ ups g kPlanar owner) :
    Event.ext botTag [(kPlanar : Int), (owner : Int), (id : Int)] ∈ (planeswalk player g).evs := by
  have he := (fold_bottom_events kPlanar (List.range g.pls.length) g).2 owner
    (List.mem_range.mpr howner) id hid
  have kept := planarBottomed_keeps_event player g _ he
  unfold planeswalk CZDeck.turnPlanarUp
  dsimp only
  split
  · rename_i hdeck
    unfold CZDeck.turnUp
    rw [hdeck]
    exact kept
  · exact List.mem_append_left _ kept

theorem planeswalk_emits_lookback (player : Nat) (g : Game) (plane : hasFaceUpPlane g = true) :
    Event.planeswalkAway player ∈ (planeswalk player g).evs ∧
      lookIn g (planeswalk player g) (.planeswalkAway player) = g := by
  constructor
  · have prior : Event.planeswalkAway player ∈ (planarBottomed player g).evs := by
      simp [planarBottomed, plane]
    unfold planeswalk CZDeck.turnPlanarUp
    dsimp only
    split
    · rename_i empty
      unfold CZDeck.turnUp
      rw [empty]
      exact prior
    · exact List.mem_append_left _ prior
  · rfl

theorem planeswalk_lookback_in_new_events (abil : GO → List GPat) (player : Nat) (g : Game)
    (plane : hasFaceUpPlane g = true) :
    let event := Event.planeswalkAway player
    let after := planeswalk player g
    event ∈ after.evs.drop g.evs.length ∧ fires abil g after event = fires abil g g event := by
  have prefixEvents (seats : List Nat) (state : Game) :
      ∃ extra, (seats.foldl (fun g owner => bottomAll kPlanar owner g) state).evs =
        state.evs ++ extra := by
    induction seats generalizing state with
    | nil => exact ⟨[], by simp⟩
    | cons seat seats ih =>
      obtain ⟨extra, events⟩ := ih (bottomAll kPlanar seat state)
      refine ⟨(ups state kPlanar seat).map (fun id =>
        Event.ext botTag [(kPlanar : Int), (seat : Int), Int.ofNat id]) ++ extra, ?_⟩
      rw [List.foldl_cons, events]
      simp [bottomAll, List.append_assoc]
  obtain ⟨extra, events⟩ := prefixEvents (List.range g.pls.length) g
  have earlier : (planarBottomed player g).evs = g.evs ++ extra ++ [Event.planeswalkAway player] := by
    simp [planarBottomed, plane, allBottom, events]
  dsimp only
  refine ⟨?_, rfl⟩
  unfold planeswalk turnPlanarUp
  dsimp only
  split
  · rename_i empty
    unfold CZDeck.turnUp
    rw [empty]
    simp [earlier, List.append_assoc]
  · simp [earlier, List.append_assoc]

/-- THEOREM (901.4, 904.4): planeswalking, setting a scheme in motion and abandoning a scheme move no
object: every plane, phenomenon and scheme card stays where it is (the command zone) -/
theorem moves_keep_objs (pl i : Nat) (g : Game) :
    (planeswalk pl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
      (setMotion pl g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
      (abandon pl i g).objs = g.objs := by
  refine ⟨?_, ?_, (abandon_book pl i g).1⟩
  · rw [planeswalk_objs, List.map_map]
    apply List.map_congr_left
    intro o _
    have kept := turnUpH_kept kPlanar (planarDeckSlot g pl) (planarBottomed pl g) o
    exact Prod.ext kept.1 kept.2.1
  · rw [setMotion, turnUp_objs, List.map_map]
    apply List.map_congr_left
    intro o _
    have kept := turnUpH_kept kScheme pl g o
    exact Prod.ext kept.1 kept.2.1

/-! ## 701.32 set in motion, 701.33 abandon -/

theorem encounter_configured (rules : Rules) (actionKey : Nat) (g : Game)
    (encounter : Nat → Nat → EffI) (configured : Rules) (start : Game) (controller source : Nat)
    (hsetup : configurePlanechase rules actionKey g none (some encounter) = some (configured, start))
    (hcontroller : controller < 64) :
    let row := g.gT.length + 1
    start.gT[row]? = some encRow ∧
      ∀ chs kicks, effChosen configured chs kicks (source, gtKey row controller source) =
        encounter controller source := by
  unfold configurePlanechase at hsetup
  dsimp only at hsetup
  split at hsetup
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hsetup
    obtain ⟨rfl, rfl⟩ := hsetup
    have hrow : g.gT.length + 1 < 64 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have bound := h.1.2
      change g.gT.length + 2 ≤ 64 at bound
      omega
    have hkey := KwTrigGen.gtKey_dec source (g.gT.length + 1) controller source hrow hcontroller
    have hne : gtKey (g.gT.length + 1) controller source ≠ 0 := by simp [gtKey, ktBase]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (by omega)]
      simp
    · intro chs kicks
      simp [effChosen, hne, hkey.2.1, hkey.2.2.1, hkey.2.2.2.1, hkey.2.2.2.2]
  · cases hsetup

/-- THEOREM (701.32b, 701.32c): setting a scheme in motion moves exactly the top card of the scheme deck
off it and turns it face up (one scheme, never more) -/
theorem setMotion_spec (pl i : Nat) (r : List Nat) (g : Game) (h : deck g kScheme pl = i :: r) :
    deck (setMotion pl g) kScheme pl = r ∧ ups (setMotion pl g) kScheme pl = ups g kScheme pl ++ [i] ∧
    (setMotion pl g).down = g.down.filter (·.1 != i) :=
  let t := deck_turnUp kScheme pl i r g h
  ⟨t.1, t.2.1, t.2.2.1⟩

/-- THEOREM (701.33a): only an ongoing scheme can be abandoned: anything else is left as it is -/
theorem abandon_needs_ongoing (pl i : Nat) (g : Game) (h : ongoing g i = false) : abandon pl i g = g := by
  simp [abandon, h]

/-- THEOREM (701.33a): only a face-up scheme can be abandoned -/
theorem abandon_needs_up (pl i : Nat) (g : Game) (h : i ∉ ups g kScheme pl) : abandon pl i g = g := by
  unfold abandon toBottom; simp [h]

/-- THEOREM (701.33b): abandoning a face-up ongoing scheme turns it face down (face-down record) and puts it
on the bottom of its owner's scheme deck -/
theorem abandon_spec (pl i : Nat) (g : Game) (ho : ongoing g i = true) (hu : i ∈ ups g kScheme pl) :
    deck (abandon pl i g) kScheme pl = deck g kScheme pl ++ [i] ∧
    ups (abandon pl i g) kScheme pl = (ups g kScheme pl).erase i ∧
    fdRow i ∈ (abandon pl i g).down := by
  unfold abandon toBottom; simp only [ho, hu, ite_true]
  refine ⟨?_, ?_, by simp⟩
  · show getL deckTag kScheme pl (setL deckTag kScheme pl _ _) = _; rw [getL_setL]
  · show getL upTag kScheme pl (setL deckTag kScheme pl _ (setL upTag kScheme pl _ g.ext)) = _
    rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL]

theorem abandonScheme_refused (g : Game) (id : Nat)
    (invalid : ∀ o, objById g id = some o →
      archenemy g o.owner = false ∨ o.zone ≠ .command ∨ o.p.ctype.testBit SB.CT.scheme = false ∨
      ongoing g id = false ∨ id ∉ ups g kScheme o.owner) :
    (abandonScheme id).run g = g := by
  unfold abandonScheme abandonOwner
  simp only [EffI.run]
  cases lookup : objById g id with
  | none => simp [lookup, EffI.run, runPrims]
  | some o =>
    rcases invalid o lookup with h | h | h | h | h <;>
      simp [lookup, EffI.run, runPrims, h]

private theorem move_command_keeps_scheme_rows (g : Game) (id key : Nat)
    (different : key ≠ StickerTrace.tag) :
    ((EffI.move id .command).run g).ext key = g.ext key := by
  simp only [EffI.run, reduceCtorEq, or_self, ite_false, entZ_other .command g _ (by decide),
    StickerClock.renewMoved_ext_other g _ key different]
  unfold moveFirst
  split
  · rfl
  · rfl

theorem abandonScheme_bottom (g : Game) (id : Nat) (o : GO)
    (found : objById g id = some o) (arch : archenemy g o.owner = true)
    (zone : o.zone = .command) (scheme : o.p.ctype.testBit SB.CT.scheme = true)
    (card : o.token = false) (on : ongoing g id = true) (up : id ∈ ups g kScheme o.owner) :
    let next := (abandonScheme id).run g
    deck next kScheme o.owner = deck g kScheme o.owner ++ [g.fresh] ∧
    ups next kScheme o.owner = (ups g kScheme o.owner).erase id ∧ fdRow g.fresh ∈ next.down ∧
    ∃ new ∈ next.objs, new.p.id = g.fresh ∧ new.zone = .command := by
  have ready : abandonOwner g id = some o.owner := by
    simp [abandonOwner, found, arch, zone, scheme, card, on, up]
  have present := List.mem_of_find?_eq_some found
  have same : o.p.id = id := by simpa [objById] using List.find?_some found
  have eligible : canMoveCardIn g .command o = true := by
    simp [canMoveCardIn, canMoveCard, zone, card, scheme]
  let moved := (EffI.move id .command).run g
  obtain ⟨new, movedNew, reborn, stillCommand⟩ := ZoneFind.move_finds_new g id .command (by decide) (by decide)
    ⟨o, present, by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨by simp [zone], eligible, same⟩⟩
  have foundNew : moved.objs.any (fun o => o.p.id == g.fresh && o.zone == .command) = true :=
    List.any_eq_true.mpr ⟨new, movedNew, by simp [reborn, stillCommand]⟩
  have deckEq : deck moved kScheme o.owner = deck g kScheme o.owner := by
    simp [deck, getL, moved, move_command_keeps_scheme_rows g id deckTag (by decide)]
  have upEq : ups moved kScheme o.owner = ups g kScheme o.owner := by
    simp [ups, getL, moved, move_command_keeps_scheme_rows g id upTag (by decide)]
  dsimp only [moved] at foundNew deckEq upEq
  dsimp only
  rw [abandonScheme_run g id o.owner ready]
  simp only [bottomNewScheme, foundNew, ite_true]
  refine ⟨?_, ?_, by simp, new, movedNew, reborn, stillCommand⟩
  · show getL deckTag kScheme o.owner (setL deckTag kScheme o.owner _ _) = _
    rw [getL_setL, deckEq]
  · show getL upTag kScheme o.owner (setL deckTag kScheme o.owner _ (setL upTag kScheme o.owner _ _)) = _
    rw [getL_setL_tag _ _ _ _ _ _ _ _ (by decide), getL_setL, upEq]

/-! ## 901.7 / 904.8: face-up cards function, deck cards don't -/

/-- THEOREM (901.7, 904.8, 311.4, 314.4): a plane / phenomenon / scheme card in the command zone has
functioning abilities (the trigger collector's hasAbil; whether each triggered one is there: trigHas): setting it in
motion / planeswalking to it (CZDeck.turnUp) turns its abilities on -/
theorem up_functions (k pl i : Nat) (r : List Nat) (g : Game) (h : deck g k pl = i :: r) (o : GO)
    (hz : o.zone = .command) (hn : o.p.nontrad = true) (hi : o.p.id = i) :
    Gm.hasAbil (CZDeck.turnUp k pl g) o = true := by
  simp [Gm.hasAbil, Gm.cmdAbil, hz, hn]

/-- 708.2a on the one pass: a face-down card (no rank-13 row, no 305.7 loss) has none of its triggered abilities -/
theorem down_silent (g : Game) (o : GO) (k : Nat) (h : fdRow o.p.id ∈ g.down)
    (ha : (UNow.abilityLines g).filterMap (UNow.uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    Gm.trigHas g o k = false := by
  have hd : g.down.any (·.1 == o.p.id) = true := List.any_eq_true.mpr ⟨_, h, by simp [fdRow]⟩
  apply Gm.trigHas_none
  have hv := Gm.abF3_pass g o ha hl
  simp only [abF3, UNow.cvOf, Prod.mk.injEq] at hv
  rw [hv.1]; simp [downNow, hd]


/-! ## the planar die (116.2i, 901.9, 107.11, 107.12, 706.7) -/

theorem pd_run (pl : Nat) (g : Game) :
    (planarDie.run pl g).evs = g.evs ++ pdEvs pl (g.dieO g.nRand 6) ∧ (planarDie.run pl g).nRand = g.nRand + 1 ∧
    (planarDie.run pl g).objs = g.objs ∧ (planarDie.run pl g).ext = g.ext ∧ (planarDie.run pl g).down = g.down := by
  simp [SAct.run, planarDie]

/-- THEOREM (116.2i, 901.9): the planar die is a special action only for the active player, holding
priority, in a main phase of their turn, with an empty stack: any other time the loop refuses it -/
theorem pd_timing (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hk : R.sa k = planarDie)
    (hd : s.cc.c.ps.stepDone = false)
    (hbad : (s.pos.step ≠ .main1 ∧ s.pos.step ≠ .main2) ∨ seatAllowed s.cc.c.ps.s.g s.pos.active pl = false ∨ s.cc.c.ps.s.stack ≠ []) :
    fcstep R ctr cpy dest tgt legal X a s (.sa pl k) = s := by
  rw [SpecialLater.sa_step R ctr cpy dest tgt legal X a s pl k hd]; unfold SpecialLater.saRes
  rw [hk]
  have refused : specialActionReady planarDie s.pos s.cc.c pl = false := by
    rcases hbad with ⟨h1, h2⟩ | h | h
    · simp [specialActionReady, planarDie, h1, h2]
    · simp [specialActionReady, planarDie, h]
    · simp [specialActionReady, planarDie, h]
  simp [refused]

/-- The planar die charges the acting player's current turn count before rolling. -/
theorem pd_payment (pos : TurnPos) (c : CS) (pl : Nat) :
    let fee : Cost := { colored := {}, generic := planarRollCount c.ps.s.g pos.turn pl }
    (specialActionReady planarDie pos c pl = true → (payS c pl fee).isSome = true) ∧
    (∀ pool, payS c pl fee = some pool →
      (specialActionApply planarDie pos c pl).pools = c.pools.set pl pool) := by
  dsimp only
  constructor
  · intro h
    simp only [specialActionReady, planarDie, Option.all_some, Bool.and_eq_true] at h
    exact h.2
  · intro pool h
    simp [specialActionApply, addSpecialActionDelays, specialActionMove, specialActionBase, specialActionPaid, planarDie, setGame, h]

/-- 116.2i / 901.9: an effect's die events do not increase the special-action fee. -/
theorem pd_effect_count (g : Game) (turn pl roller face : Nat) :
    planarRollCount { g with evs := g.evs ++ pdEvs roller face } turn pl =
      planarRollCount g turn pl := by
  by_cases hc : face = pdChaos <;> by_cases hp : face = pdPW <;>
    simp [planarRollCount, pdEvs, hc, hp, planarRollTag, chaosTag, pwTag, beq_iff_eq]

theorem pd_effect_roll (g : Game) (turn player roller : Nat) :
    let after := (rollPlanar roller).run g
    after.nRand = g.nRand + 1 ∧
    Event.roll roller 6 (g.dieO g.nRand 6) 2 ∈ after.evs ∧
    planarRollCount after turn player = planarRollCount g turn player := by
  exact ⟨rfl, by simp [rollPlanar, EffI.run, pdEvs],
    pd_effect_count g turn player roller (g.dieO g.nRand 6)⟩

/-- 901.9 / 901.12d: one action increases only that player's count for the current turn. -/
theorem pd_action_count (g : Game) (pos : TurnPos) (turn pl roller : Nat) :
    planarRollCount ((specialActionAt planarDie pos).run roller g) turn pl =
      planarRollCount g turn pl + (if turn = pos.turn ∧ pl = roller then 1 else 0) := by
  have h := pd_effect_count g turn pl roller (g.dieO g.nRand 6)
  simp only [planarRollCount] at h
  simp only [specialActionAt, planarDie, SAct.run, planarRollCount, ← List.append_assoc,
    List.filter_append, List.length_append] at h ⊢
  rw [h]
  by_cases ht : turn = pos.turn <;> by_cases hp : pl = roller <;>
    simp_all [beq_iff_eq] <;> omega

/-- THEOREM (116.2i, 116.3, 901.9): taken: the game is the roll's game (the loop then collects what it
triggered and checks state-based actions, fcRound); no stack entry is made for the roll itself -/
theorem pd_taken (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (hk : R.sa k = planarDie)
    (hd : s.cc.c.ps.stepDone = false)
    (hok : specialActionReady (R.sa k) s.pos s.cc.c pl = true) :
    fcstep R ctr cpy dest tgt legal X a s (.sa pl k) =
      { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := specialActionApply planarDie s.pos s.cc.c pl } } := by
  rw [SpecialLater.sa_step R ctr cpy dest tgt legal X a s pl k hd]; unfold SpecialLater.saRes
  rw [if_pos hok, hk]

/-- THEOREM (901.9d, 706.7): rolling the planar die is a die roll: the roll event (six sides, the natural
result) is logged, so "whenever a player rolls one or more dice" abilities see it; its kind (2) tells it
apart from rolls whose numerical result effects may modify -/
theorem pd_roll_event (pl : Nat) (g : Game) :
    Event.roll pl 6 (g.dieO g.nRand 6) 2 ∈ (planarDie.run pl g).evs := by
  rw [(pd_run pl g).1]; simp [pdEvs]

/-- THEOREM (901.9a): a blank face: only the roll is logged (nothing happens) -/
theorem pd_blank (pl : Nat) (g : Game) (h1 : g.dieO g.nRand 6 ≠ pdChaos) (h2 : g.dieO g.nRand 6 ≠ pdPW) :
    (planarDie.run pl g).evs = g.evs ++ [Event.roll pl 6 (g.dieO g.nRand 6) 2] := by
  rw [(pd_run pl g).1]; simp [pdEvs, h1, h2]

/-- 901.9a: the paid action's blank face produces no planar effect. -/
theorem pd_blank_action (pos : TurnPos) (c : CS) (player : Nat)
    (hc : c.ps.s.g.dieO c.ps.s.g.nRand 6 ≠ pdChaos)
    (hp : c.ps.s.g.dieO c.ps.s.g.nRand 6 ≠ pdPW) :
    (specialActionApply planarDie pos c player).ps.s.g.evs =
      c.ps.s.g.evs ++ [Event.roll player 6 (c.ps.s.g.dieO c.ps.s.g.nRand 6) 2,
        Event.ext planarRollTag [(pos.turn : Int), (player : Int)]] := by
  simp [specialActionApply, addSpecialActionDelays, specialActionMove, specialActionBase, specialActionAt, setGame, SAct.run, planarDie, pdEvs, hc, hp]

/-- THEOREM (901.9b, 311.7, 107.12, 311.5, 901.6): the {CHAOS} face: chaos ensues, and with the chaos row in
the game's inherent table every face-up plane's chaos ability triggers, controlled by the planar
controller (the active player) -/
theorem pd_chaos (pl : Nat) (g : Game) (h : g.dieO g.nRand 6 = pdChaos) (j : Nat) (ht : g.gT[j]? = some chaosRow)
    (i : Nat) (hi : i ∈ idsK g.ext upTag kPlanar) (hp : hasType g.view i SB.CT.plane = true) :
    Event.ext chaosTag [(pl : Int)] ∈ (planarDie.run pl g).evs ∧
    (⟨planarController g.view, (i, gtKey j (planarController g.view) i)⟩ : Waiting (Nat × Nat)) ∈ gtFires (planarDie.run pl g) (Event.ext chaosTag [(pl : Int)]) := by
  refine ⟨by rw [(pd_run pl g).1]; simp [pdEvs, h], ?_⟩
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, chaosRow, by simpa [SAct.run, planarDie] using ht, (planarController g.view, i), ?_, rfl⟩
  have hv : hasType (planarDie.run pl g).view i SB.CT.plane = true := by simpa [SAct.run, planarDie, Game.view, hasType] using hp
  simp only [chaosRow, if_pos rfl, ite_true, List.mem_map, List.mem_filter]
  refine ⟨i, ⟨?_, hv⟩, ?_⟩
  · simpa [SAct.run, planarDie, Game.view] using hi
  · rfl

theorem chaosInstruction_fires (g : Game) (id row : Nat)
    (hrow : g.gT[row]? = some chaosRow)
    (hplane : hasType g.view id SB.CT.plane = true)
    (hup : id ∈ idsK g.ext upTag kPlanar) :
    let event := Event.ext chaosTag [(g.apl : Int)]
    let after := (chaosInstruction none).run g
    event ∈ after.evs ∧
      (⟨planarController g.view, (id, gtKey row (planarController g.view) id)⟩ : Waiting (Nat × Nat)) ∈ gtFires after event := by
  refine ⟨by simp [chaosInstruction, EffI.run], ?_⟩
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨row, chaosRow, hrow, (planarController g.view, id), ?_, rfl⟩
  simp only [chaosRow, chaosInstruction, EffI.run, Game.view, planarController, ite_true, List.mem_map, List.mem_filter]
  exact ⟨id, ⟨hup, hplane⟩, rfl⟩

/-- 311.7: targeted chaos names only the designated plane, even when it is
revealed in a planar deck instead of face up. -/
theorem chaosInstruction_revealed (g : Game) (id : Nat)
    (hplane : hasType g.view id SB.CT.plane = true)
    (hdeck : id ∈ idsK g.ext deckTag kPlanar) (hr : (id, none) ∈ g.rvl) :
    let event := Event.ext chaosTag [(g.apl : Int), (id : Int)]
    let after := (chaosInstruction (some id)).run g
    after.evs = g.evs ++ [event] ∧ chaosRow after.view event = [(planarController g.view, id)] := by
  have ht : hasType ((chaosInstruction (some id)).run g).view id SB.CT.plane = true := hplane
  simp [chaosInstruction, EffI.run, hdeck, hr, chaosRow, hasType, Game.view, planarController] at ht ⊢
  simp [ht] <;> rfl

/-- THEOREM (901.9c, 901.8, 107.11): the {PW} face: the planeswalking ability triggers for the player who
rolled -/
theorem pd_pw (pl : Nat) (g : Game) (h : g.dieO g.nRand 6 = pdPW) (j : Nat) (ht : g.gT[j]? = some pwRow) :
    Event.ext pwTag [(pl : Int)] ∈ (planarDie.run pl g).evs ∧
    (⟨pl, (pl, gtKey j pl pl)⟩ : Waiting (Nat × Nat)) ∈ gtFires (planarDie.run pl g) (Event.ext pwTag [(pl : Int)]) := by
  refine ⟨by rw [(pd_run pl g).1]; simp [pdEvs, h], ?_⟩
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, pwRow, by simpa [SAct.run, planarDie] using ht, (pl, pl), ?_, rfl⟩
  simp [pwRow]

/-- The configured row produces the roller's stack key, and that key
resolves to the planeswalk effect through the ordinary ability lookup. -/
theorem pw_configured (rules : Rules) (actionKey : Nat) (g : Game)
    (configured : Rules) (start : Game) (player : Nat)
    (hsetup : configurePlanechase rules actionKey g = some (configured, start))
    (hplayer : player < 64) (hface : start.dieO start.nRand 6 = pdPW) :
    let key := (player, gtKey g.gT.length player player)
    configured.sa actionKey = planarDie ∧
      (⟨player, key⟩ : Waiting (Nat × Nat)) ∈
        gtFires (planarDie.run player start) (Event.ext pwTag [(player : Int)]) ∧
      ∀ state chs kicks, (effChosen configured chs kicks key).run state =
        if canPlaneswalk state player then planeswalk player (renewPlanarObjects.run state) else state := by
  unfold configurePlanechase at hsetup
  dsimp only at hsetup
  split at hsetup
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hsetup
    obtain ⟨rfl, rfl⟩ := hsetup
    have hrow : g.gT.length < 64 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have bound := h.1.2
      change g.gT.length + 1 ≤ 64 at bound
      omega
    have hregistered : (g.gT ++ [pwRow])[g.gT.length]? = some pwRow := by
      simp
    have hkey := KwTrigGen.gtKey_dec player g.gT.length player player hrow hplayer
    have hne : gtKey g.gT.length player player ≠ 0 := by simp [gtKey, ktBase]
    refine ⟨by simp, (pd_pw _ _ hface _ hregistered).2, ?_⟩
    intro state chs kicks
    simp [effChosen, hne, hkey.2.1, hkey.2.2.1, hkey.2.2.2.1, planeswalkBy_run]
  · cases hsetup

theorem registered_planeswalking_entry (rules : Rules) (actionKey : Nat) (g : Game)
    (chaos encounter : Option (Nat → Nat → EffI)) (configured : Rules) (start : Game)
    (hsetup : configurePlanechase rules actionKey g chaos encounter = some (configured, start))
    (entry : Nat × Nat) :
    isPlaneswalkingEntry start entry = (isGT entry && ktJ entry == g.gT.length) := by
  unfold configurePlanechase at hsetup
  dsimp only at hsetup
  split at hsetup
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsetup
    obtain ⟨rfl, rfl⟩ := hsetup
    by_cases same : ktJ entry = g.gT.length
    · simp [isPlaneswalkingEntry, same]
    · have castNe : (ktJ entry : Int) ≠ (g.gT.length : Int) := by omega
      have falseKey : (ktJ entry == g.gT.length) = false := beq_eq_false_iff_ne.mpr same
      simp [isPlaneswalkingEntry, castNe, falseKey]
  · cases hsetup

theorem chaos_configured (rules : Rules) (actionKey : Nat) (g : Game)
    (chaos : Nat → Nat → EffI) (configured : Rules) (start : Game) (controller source : Nat)
    (hsetup : configurePlanechase rules actionKey g (some chaos) = some (configured, start))
    (hcontroller : controller < 64) :
    let row := g.gT.length + 1
    start.gT[row]? = some chaosRow ∧
      ∀ chs kicks, effChosen configured chs kicks (source, gtKey row controller source) =
        chaos controller source := by
  unfold configurePlanechase at hsetup
  dsimp only at hsetup
  split at hsetup
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hsetup
    obtain ⟨rfl, rfl⟩ := hsetup
    have hrow : g.gT.length + 1 < 64 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have bound := h.1.2
      change g.gT.length + 2 ≤ 64 at bound
      omega
    have hkey := KwTrigGen.gtKey_dec source (g.gT.length + 1) controller source hrow hcontroller
    have hne : gtKey (g.gT.length + 1) controller source ≠ 0 := by simp [gtKey, ktBase]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (by omega)]
      simp
    · intro chs kicks
      simp [effChosen, hne, hkey.2.1, hkey.2.2.1, hkey.2.2.2.1, hkey.2.2.2.2]
  · cases hsetup

abbrev pwE := planeswalkBy

theorem pwE_run (pl : Nat) (g : Game) :
    (pwE pl).run g =
      if canPlaneswalk g pl then planeswalk pl (renewPlanarObjects.run g) else g := planeswalkBy_run pl g

/-! ## encounter, set in motion: inherent rows -/

/-- THEOREM (312.5, 312.4): planeswalking to a phenomenon triggers its encounter ability, controlled by the
planar controller -/
theorem enc_fires (pl i : Nat) (g : Game) (j : Nat) (ht : g.gT[j]? = some encRow)
    (hp : hasType g.view i SB.CT.phenomenon = true) :
    (⟨planarController g.view, (i, gtKey j (planarController g.view) i)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (Event.ext evTag [(kPlanar : Int), (pl : Int), (i : Int)]) := by
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, encRow, ht, (planarController g.view, i), ?_, rfl⟩
  simp only [encRow, kPlanar]; rw [if_pos (by simp)]; simp only [List.drop, List.map, List.filter, List.mem_map]; refine ⟨i, ?_, rfl⟩; simp [show hasType g.view i SB.CT.phenomenon = true from hp]

/-- THEOREM (701.32b, 314.5, 109.4f, 904.7, 109.2d, 314.7): setting scheme i in motion triggers its
"when you set this scheme in motion" ability with i itself as "this scheme", controlled by its owner pl -/
theorem motion_fires (pl i : Nat) (g : Game) (j : Nat) (ht : g.gT[j]? = some motionRow) :
    (⟨pl, (i, gtKey j pl i)⟩ : Waiting (Nat × Nat)) ∈ gtFires g (Event.ext evTag [(kScheme : Int), (pl : Int), (i : Int)]) := by
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, motionRow, ht, (pl, i), ?_, rfl⟩
  simp [motionRow, kScheme]

/-- 109.2d and 109.4f: setting the top scheme of its owner's deck in
motion keeps that card as the ability's source and its owner as controller. -/
theorem setMotion_uses_this_scheme (g : Game) (scheme : GO) (rest : List Nat) (j : Nat)
    (hdeck : deck g kScheme scheme.owner = scheme.p.id :: rest)
    (hrow : g.gT[j]? = some motionRow) :
    let started := setMotion scheme.owner g
    let event := Event.ext evTag [(kScheme : Int), (scheme.owner : Int), (scheme.p.id : Int)]
    event ∈ started.evs ∧
      (⟨scheme.owner, (scheme.p.id, gtKey j scheme.owner scheme.p.id)⟩ : Waiting (Nat × Nat)) ∈
        gtFires started event := by
  have row : (setMotion scheme.owner g).gT[j]? = some motionRow := by
    simpa [setMotion, CZDeck.turnUp, hdeck] using hrow
  exact ⟨by simp [setMotion, CZDeck.turnUp, hdeck], motion_fires _ _ _ j row⟩

/-- The archenemy's precombat main phase turns the top scheme face up
and emits its set-in-motion event through the regular turn-based action. -/
theorem scheme_main1 (R : Rules) (pos : TurnPos) (g : Game) (id : Nat) (rest : List Nat)
    (htba : R.tba = variantTba) (hstep : pos.step = .main1)
    (harch : archenemy g pos.active = true) (hdeck : deck g kScheme pos.active = id :: rest)
    (hvalid : ownedCommandScheme g pos.active id = true) :
    let next := tbaG R pos g
    deck next kScheme pos.active = rest ∧
      ups next kScheme pos.active = ups g kScheme pos.active ++ [id] ∧
      next.down = g.down.filter (·.1 != id) ∧
      Event.ext evTag [(kScheme : Int), (pos.active : Int), (id : Int)] ∈ next.evs := by
  dsimp only
  simp only [tbaG, htba, hstep, variantTba, SAct.run, decide_true, beq_self_eq_true,
    Bool.and_true, if_true, tbaF, harch, hdeck, List.head?_cons, Option.any_some, hvalid,
    Bool.true_and]
  cases ha : hasAttr (setMotion pos.active g) pos.active <;>
    simp only [Bool.false_eq_true, if_false, if_true, rollVisitG, setMotion, CZDeck.turnUp, hdeck] <;>
    simp [deck, ups, getL_setL, getL_setL_tag upTag deckTag _ _ _ _ _ _ (by decide)]

/-- A lit Attraction's visit trigger is collected in the main phase's
initial trigger batch, after the turn-based roll has taken place. -/
theorem visit_turn_trigger (R : Rules) (X : RCtx) (pos : TurnPos) (s : WG) (row id : Nat)
    (configured : R.tba = variantTba) (main : pos.step = .main1) :
    let before := loreG pos (dnEnter X pos (enterP pos s.g))
    let ready := (entW0 R X pos s).g
    let roll := Event.roll pos.active 6 (before.dieO before.nRand 6) 1
    (archenemy before pos.active &&
      (deck before kScheme pos.active).head?.any (ownedCommandScheme before pos.active)) = false →
    hasAttr before pos.active = true →
    ready.gT[row]? = some visitRow →
    (pos.active, id) ∈ visitRow ready.view roll →
    R.tonce (id, gtKey row pos.active id) = false →
    (⟨pos.active, (id, gtKey row pos.active id)⟩ : Waiting (Nat × Nat)) ∈ (entW R X pos s).pend := by
  intro before ready roll noScheme controls registered visited repeatable
  have event : roll ∈ stepTbaEvents R X pos s.g := by
    simp only [stepTbaEvents, configured, main, variantTba, beq_self_eq_true, decide_true,
      Bool.and_true, if_true, tbaF, before, noScheme, Bool.false_eq_true, if_false, controls, rollVisitG, roll]
    simp
  have triggered := (KwTrigGen.gt_fires_iff ready roll
      (⟨pos.active, (id, gtKey row pos.active id)⟩ : Waiting (Nat × Nat))).mpr
    ⟨row, visitRow, registered, (pos.active, id), visited, rfl⟩
  unfold entW queueStateTriggers
  apply List.mem_append_left
  exact CovW3_K15.kt_begT_more R.abil pos _ R.tmore R.tonce _ _ roll
    (by simp [event]) (List.mem_append_right _ triggered) repeatable

theorem motion_configured (rules : Rules) (g : Game) (motion : Nat → Nat → EffI)
    (configured : Rules) (start : Game) (owner source : Nat)
    (hsetup : configureArchenemy rules g motion = some (configured, start))
    (howner : owner < 64) :
    configured.tba = variantTba ∧ start.gT[g.gT.length]? = some motionRow ∧
      ∀ chs kicks, effChosen configured chs kicks (source, gtKey g.gT.length owner source) =
        motion owner source := by
  unfold configureArchenemy at hsetup
  dsimp only at hsetup
  split at hsetup
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at hsetup
    obtain ⟨rfl, rfl⟩ := hsetup
    have hrow : g.gT.length < 64 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hkey := KwTrigGen.gtKey_dec source g.gT.length owner source hrow howner
    have hne : gtKey g.gT.length owner source ≠ 0 := by simp [gtKey, ktBase]
    refine ⟨rfl, by simp, ?_⟩
    intro chs kicks
    simp [effChosen, hne, hkey.2.1, hkey.2.2.1, hkey.2.2.2.1, hkey.2.2.2.2]
  · cases hsetup

end CR.CovW4_K34
