import CR.FaceDown
import CR.GameValidP3
import CR.FDPiles
import CR.StickerClock
/-!
# 708.2-708.3 face-down permanents made by the loop's effects (R22, GAPS 315a)

Cards that enter a zone face down use the timestamp assigned by the zone change.
`markDownE` records their face-down profile. `faceDownE` turns a permanent already
on the battlefield face down and gives it a new timestamp (613.7f). Neither
effect generates a zone-change event.
-/
namespace CR.FaceDownLoop
open CR CR.Gm CR.GameValid

/-- 708.2a: the default face-down profile: 2/2, no abilities -/
def prof22 : (Int × Int) × Nat := ((2, 2), 0)

theorem turnDown_book (i : Nat) (prof : (Int × Int) × Nat) : BookOnly (fun g => turnDown g i prof) := by
  intro g; dsimp only
  unfold turnDown; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- Record that a card entered its new zone face down. Entry supplies its timestamp. -/
def markDownE (i : Nat) (prof : (Int × Int) × Nat) : EffI := .book (fun g => turnDown g i prof) (turnDown_book i prof)

/-- 708.2a: with no listed characteristics -/
def markDown22 (i : Nat) : EffI := markDownE i prof22

theorem run_eq (g : Game) (i prof) : (markDownE i prof).run g = turnDown g i prof := rfl

theorem run_objs (g : Game) (i prof) : ((markDownE i prof).run g).objs = g.objs := by
  rw [run_eq]; unfold turnDown; split <;> rfl

theorem run_evs (g : Game) (i prof) : ((markDownE i prof).run g).evs = g.evs := by
  rw [run_eq]; unfold turnDown; split <;> rfl

theorem turnDown_new (g : Game) (i prof) (h : downOf g i = none) :
    turnDown g i prof = { g with down := (i, prof) :: g.down } := by simp [turnDown, h]

theorem run_down (g : Game) (i prof) (h : downOf g i = none) :
    downOf ((markDownE i prof).run g) i = some prof := by
  rw [run_eq, turnDown_new g i prof h]; simp [downOf]

theorem run_base22 (base : Nat → Int × Int) (g : Game) (i : Nat) (h : downOf g i = none) :
    baseFD base ((markDown22 i).run g) i = (2, 2) := by
  rw [markDown22, run_eq]; exact down_base base g i prof22 h

theorem run_idem (g : Game) (i prof) (h : (downOf g i).isSome) : (markDownE i prof).run g = g := by
  rw [run_eq]; exact turnDown_idem g i prof prof h

theorem up_after_down (g : Game) (i prof) (h : downOf g i = none) :
    turnUp ((markDownE i prof).run g) i = g := by
  have hf : g.down.find? (·.1 == i) = none := by simpa [downOf] using h
  have hfil : g.down.filter (·.1 != i) = g.down := List.filter_eq_self.mpr (fun x hx => by
    have := List.find?_eq_none.mp hf x hx; simpa using this)
  rw [run_eq, turnDown_new g i prof h]; simp only [turnUp, List.filter_cons]; simp [hfil]

def canHideLayout (o : GO) : Bool :=
  o.lay != Lay.tdfc && o.lay != Lay.mdfc && o.lay != Lay.meld

def canTurnDown (g : Game) (i : Nat) : Bool :=
  (downOf g i).isNone &&
    g.objs.any (fun o => o.p.id == i && onBf o && canHideLayout o) &&
    !(g.objs.any (fun o => o.partOf == some i && !canHideLayout o))

private def downStamp (i : Nat) (g : Game) (o : GO) : GO :=
  if canTurnDown g i && o.p.id == i && onBf o then
    { o with p := { o.p with ts := g.fresh } }
  else o

private theorem downStamp_kept (i : Nat) (g : Game) : Kept (downStamp i g) := by
  intro o
  unfold downStamp
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def newlyHiddenComponents (g : Game) (i : Nat) : List Nat :=
  (g.objs.filter (fun o => o.partOf == some i && (downOf g o.p.id).isNone)).map (·.p.id)

private def hideGroup (i : Nat) (prof : (Int × Int) × Nat) (g : Game) : Game :=
  let hidden := turnDown g i prof
  let components := newlyHiddenComponents g i
  { hidden with
    down := hidden.down ++ components.map (fun component => (component, prof))
    fresh := g.fresh + 1
    dkwp := g.dkwp.filter (fun row => row.1 != i && !components.contains row.1) }

private def downBook (i : Nat) (prof : (Int × Int) × Nat) (g : Game) : Game :=
  if canTurnDown g i then
    StickerClock.renew (hideGroup i prof g) i
  else g

/-- 708.2b/613.7f: turning a face-up permanent face down consumes a timestamp. -/
def faceDownE (i : Nat) (prof : (Int × Int) × Nat) : EffI :=
  .gen (downStamp i) (downBook i prof)
    (downStamp_kept i)
    (by
      intro g
      unfold downBook
      split
      · have h := turnDown_book i prof g
        have clock : g.fresh + 1 ≤ (StickerClock.renew
            (hideGroup i prof g) i).fresh := by
          simp [StickerClock.renew, hideGroup]
        exact ⟨h.1, Nat.le_trans (Nat.le_succ _) clock, h.2.2⟩
      · simp)

def faceDown22 (i : Nat) : EffI := faceDownE i prof22

theorem faceDown_timestamp (g : Game) (i : Nat) (prof : (Int × Int) × Nat) (o : GO)
    (hd : downOf g i = none) (ho : o ∈ g.objs) (hi : o.p.id = i) (hb : onBf o = true)
    (hl : canHideLayout o = true)
    (hp : (g.objs.any (fun o => o.partOf == some i && !canHideLayout o)) = false) :
    let result := (faceDownE i prof).run g
    { o with p := { o.p with ts := g.fresh } } ∈ result.objs ∧
      g.fresh + 1 ≤ result.fresh ∧ downOf result i = some prof := by
  have hc : canTurnDown g i = true := by
    have eligible : g.objs.any (fun o => o.p.id == i && onBf o && canHideLayout o) = true :=
      List.any_eq_true.mpr ⟨o, ho, by simp [hi, hb, hl]⟩
    simp [canTurnDown, hd, eligible, hp]
  simp only [faceDownE, EffI.run]
  change _ ∈ (genRun (downStamp i) (downBook i prof) g).objs ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · refine List.mem_map.mpr ⟨o, ho, ?_⟩
    simp [downStamp, hc, hi, hb]
  · simpa only [genRun, downBook, hc, ite_true, hideGroup] using
      StickerClock.renew_fresh_le
        (hideGroup i prof g) i
  · simp [genRun, downBook, hc, hideGroup, turnDown_new _ _ _ hd, downOf, StickerClock.renew]

/-- 708.3: turning a permanent face down leaves object identities and zones intact. -/
theorem faceDown_idz (g : Game) (i : Nat) (prof : (Int × Int) × Nat) :
    ((faceDownE i prof).run g).objs.map (fun o => (o.p.id, o.zone)) =
      g.objs.map (fun o => (o.p.id, o.zone)) :=
  genRun_idz (downStamp i) (downBook i prof) (downStamp_kept i) g

theorem faceDown_evs (g : Game) (i : Nat) (prof : (Int × Int) × Nat) :
    ((faceDownE i prof).run g).evs = g.evs := by
  change (downBook i prof g).evs = g.evs
  unfold downBook
  split
  · exact run_evs g i prof
  · rfl

/-- A new face-down profile with no keyword parameters does not inherit an old profile's parameters. -/
theorem faceDown_params (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (allowed : canTurnDown g i = true) : downKwp ((faceDownE i prof).run g) i = [] := by
  have missing : (g.dkwp.filter (fun row => row.1 != i && !(newlyHiddenComponents g i).contains row.1)).find?
      (·.1 == i) = none := by
    rw [List.find?_eq_none]
    intro row mem
    have kept := (List.mem_filter.mp mem).2
    simp only [Bool.and_eq_true] at kept
    simpa using kept.1
  simp only [faceDownE, EffI.run, genRun, downBook, allowed, ite_true, hideGroup, downKwp, StickerClock.renew]
  rw [missing]
  rfl

theorem face_down_hides_component (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (allowed : canTurnDown g i = true) (component : GO)
    (present : component ∈ g.objs) (part : component.partOf = some i) :
    downNow ((faceDownE i prof).run g) component.p.id = true := by
  change downNow (downBook i prof g) component.p.id = true
  unfold downBook
  rw [ite_eq_left allowed]
  cases already : downOf g component.p.id with
  | none =>
    have claimed : component.p.id ∈ newlyHiddenComponents g i :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨present, by simp [part, already]⟩)
    have logged : (component.p.id, prof) ∈
        (newlyHiddenComponents g i).map (fun id => (id, prof)) := List.mem_map_of_mem claimed
    unfold downNow hideGroup StickerClock.renew
    exact List.any_eq_true.mpr ⟨_, List.mem_append_right _ logged, by simp⟩
  | some old =>
    have oldRow : (component.p.id, old) ∈ g.down := by
      unfold downOf at already
      obtain ⟨row, found, properties⟩ := Option.map_eq_some_iff.mp already
      have selected : (row.1 == component.p.id) = true :=
        List.find?_some (p := fun entry : Nat × (Int × Int) × Nat => entry.1 == component.p.id) found
      have same : row.1 = component.p.id := beq_iff_eq.mp selected
      have member := List.mem_of_find?_eq_some found
      cases row
      simp_all
    have preserved : (component.p.id, old) ∈ (turnDown g i prof).down := by
      unfold turnDown
      split
      · exact oldRow
      · exact List.mem_cons_of_mem _ oldRow
    unfold downNow hideGroup StickerClock.renew
    exact List.any_eq_true.mpr ⟨_, List.mem_append_left _ preserved, by simp⟩

private theorem faceDown_blocked (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (h : canTurnDown g i = false) : (faceDownE i prof).run g = g := by
  have he : downStamp i g = id := by
    funext o
    simp [downStamp, h]
  simp [faceDownE, EffI.run, genRun, downBook, he, h]

theorem faceDown_already_down (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (hd : (downOf g i).isSome = true) : (faceDownE i prof).run g = g := by
  apply faceDown_blocked
  cases h : downOf g i <;> simp_all [canTurnDown]

private theorem eq_of_id (objs : List GO) (unique : (objs.map (·.p.id)).Nodup)
    (o p : GO) (ho : o ∈ objs) (hp : p ∈ objs) (same : o.p.id = p.p.id) : o = p := by
  induction objs with
  | nil => simp at ho
  | cons first rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    simp only [List.mem_cons] at ho hp
    rcases ho with rfl | ho <;> rcases hp with rfl | hp
    · rfl
    · exact (unique.1 (same ▸ List.mem_map_of_mem hp)).elim
    · exact (unique.1 (same ▸ List.mem_map_of_mem ho)).elim
    · exact ih unique.2 ho hp

/-- 712.13 and 713.7: forbidden card layouts prevent a face-down transition. -/
theorem faceDown_layout_blocked (g : Game) (o : GO) (prof : (Int × Int) × Nat)
    (unique : (g.objs.map (·.p.id)).Nodup) (mem : o ∈ g.objs) (layout : canHideLayout o = false) :
    (faceDownE o.p.id prof).run g = g := by
  have hn : g.objs.any (fun p => p.p.id == o.p.id && onBf p && canHideLayout p) = false := by
    apply List.any_eq_false.mpr
    intro p hp
    by_cases same : p.p.id = o.p.id
    · have eq := eq_of_id g.objs unique p o hp mem same
      simp [eq, layout]
    · simp [same]
  apply faceDown_blocked
  simp [canTurnDown, hn]

theorem faceDown_dfc_blocked (g : Game) (o : GO) (prof : (Int × Int) × Nat)
    (unique : (g.objs.map (·.p.id)).Nodup) (mem : o ∈ g.objs)
    (layout : o.lay = Lay.tdfc ∨ o.lay = Lay.mdfc) :
    (faceDownE o.p.id prof).run g = g := by
  apply faceDown_layout_blocked g o prof unique mem
  rcases layout with h | h <;> simp [canHideLayout, h]

theorem faceDown_meld_blocked (g : Game) (o : GO) (prof : (Int × Int) × Nat)
    (unique : (g.objs.map (·.p.id)).Nodup) (mem : o ∈ g.objs) (layout : o.lay = Lay.meld) :
    (faceDownE o.p.id prof).run g = g :=
  faceDown_layout_blocked g o prof unique mem (by simp [canHideLayout, layout])

/-- 731.2j: a double-faced component prevents a merged permanent from turning face down. -/
theorem faceDown_component_blocked (g : Game) (i : Nat) (prof : (Int × Int) × Nat)
    (o : GO) (ho : o ∈ g.objs) (hp : o.partOf = some i) (hl : canHideLayout o = false) :
    (faceDownE i prof).run g = g := by
  have hc : g.objs.any (fun o => o.partOf == some i && !canHideLayout o) = true :=
    List.any_eq_true.mpr ⟨o, ho, by simp [hp, hl]⟩
  apply faceDown_blocked
  simp [canTurnDown, hc]

/-! ## 708.2a/701.58a profile keyword parameters (R27, GAPS 330a): Game.dkwp, read by Game.kwP6 -/

/-- turn i face down with profile prof whose parameterised keywords are kps (cloak: ward {2});
already face down: nothing (708.2b) -/
def turnDownK (g : Game) (i : Nat) (prof : (Int × Int) × Nat) (kps : List (Nat × Nat)) : Game :=
  if (downOf g i).isSome then g else { g with down := (i, prof) :: g.down, dkwp := (i, kps) :: g.dkwp }

theorem turnDownK_book (i : Nat) (prof kps) : BookOnly (fun g => turnDownK g i prof kps) := by
  intro g; dsimp only
  unfold turnDownK; split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def faceDownKE (i : Nat) (prof : (Int × Int) × Nat) (kps : List (Nat × Nat)) : EffI :=
  .book (fun g => turnDownK g i prof kps) (turnDownK_book i prof kps)

theorem turnDownK_new (g : Game) (i prof kps) (h : downOf g i = none) :
    turnDownK g i prof kps = { g with down := (i, prof) :: g.down, dkwp := (i, kps) :: g.dkwp } := by
  simp [turnDownK, h]

/-- the record: face down, with the profile and exactly the listed parameters -/
theorem turnDownK_reads (g : Game) (i prof kps) (h : downOf g i = none) :
    downOf (turnDownK g i prof kps) i = some prof ∧ downNow (turnDownK g i prof kps) i = true ∧
    downKwp (turnDownK g i prof kps) i = kps := by
  rw [turnDownK_new g i prof kps h]; simp [downOf, downNow, downKwp]

/-- THEOREM (708.2a): a face-down object with no layer-6 effects has exactly its profile's
keyword parameters: the printed ones (protection qualities, landwalk types, ward costs) are gone -/
theorem kwP6_down (g : Game) (o : GO) (hd : downNow g o.p.id = true) (h : kwPEffsOf g o = []) (hP : lsAllP g = []) (hX : (g.ext lsTag).filterMap (UNow.uX g) = []) (hT : g.txt.filter (·.1 == o.p.id) = []) :
    kwP6 g o = (downKwp g o.p.id).filter (fun k => !(keywordBanMask g o.p.id).testBit k.1) := by
  rw [kwP6_eq _ _ hP hX hT]; simp [kwpBase, hd, h, chars_nil]

/-- 708.8: once face up again (no layer-6 effects), the printed parameters (as layer 1 leaves them: l1, no face-down step) are back -/
theorem kwP6_up (g : Game) (o : GO) (h : kwPEffsOf (turnUp g o.p.id) o = []) (hP : lsAllP (turnUp g o.p.id) = []) (hX : ((turnUp g o.p.id).ext lsTag).filterMap (UNow.uX (turnUp g o.p.id)) = []) (hT : (turnUp g o.p.id).txt.filter (·.1 == o.p.id) = []) :
    kwP6 (turnUp g o.p.id) o = ((l1 (turnUp g o.p.id) o.p).kwp.filter
      fun k => !(keywordBanMask (turnUp g o.p.id) o.p.id).testBit k.1) := by
  have hu : downNow (turnUp g o.p.id) o.p.id = false := by
    simp [downNow, turnUp]
  rw [kwP6_eq _ _ hP hX hT]; simp [kwpBase, hu, h, chars_nil]

/-- 406.3 (R22): exile card t face down: move it to exile, then turn the new object face down;
R24 (GAPS 330b): only if the move made a new object (the object counter moved) -/
def exileFD (t : Nat) (prof : (Int × Int) × Nat) : EffI :=
  .bind (.move t .exile) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then markDownE j prof else .prims 0 []))

theorem exileFD_run (g : Game) (t prof) (h : g.fresh < ((EffI.move t .exile).run g).fresh) :
    (exileFD t prof).run g = turnDown ((EffI.move t .exile).run g) g.fresh prof := by
  have e : (exileFD t prof).run g = ((fun b => if b = 1 then markDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .exile).run g).fresh then 1 else 0)).run ((EffI.move t .exile).run g) := rfl
  rw [e, if_pos h]; rfl

/-- nothing was exiled: nothing is turned face down -/
theorem exileFD_none (g : Game) (t prof) (h : ¬ g.fresh < ((EffI.move t .exile).run g).fresh) :
    (exileFD t prof).run g = (EffI.move t .exile).run g := by
  have e : (exileFD t prof).run g = ((fun b => if b = 1 then markDownE g.fresh prof else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .exile).run g).fresh then 1 else 0)).run ((EffI.move t .exile).run g) := rfl
  rw [e, if_neg h]; rfl

/-- 406.3: the card exiled face down (the new object, id = the old fresh counter) is face down -/
theorem exileFD_down (g : Game) (t prof) (hm : g.fresh < ((EffI.move t .exile).run g).fresh)
    (h : downOf ((EffI.move t .exile).run g) g.fresh = none) :
    downOf ((exileFD t prof).run g) g.fresh = some prof := by
  rw [exileFD_run g t prof hm, turnDown_new _ _ _ h]; simp [downOf]

/-! ## 406.4 piles on the loop (R26, GAPS 320): Game.dpile / Game.dlook, read by CR/FDPiles -/

/-- 406.4: record card j's pile key (when, how) and who may look at it (406.3: the effect says) -/
def pileG (j : Nat) (key : Nat × Nat) (lookers : List Nat) (g : Game) : Game :=
  { g with dpile := (j, key.1, key.2) :: g.dpile, dlook := lookers.map (fun p => (p, j)) ++ g.dlook }

theorem pileG_book (j key lookers) : BookOnly (pileG j key lookers) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- 406.3/406.4: exile card t face down with profile prof into the pile `key`, lookers may look at it -/
def exileFDP (t : Nat) (prof : (Int × Int) × Nat) (key : Nat × Nat) (lookers : List Nat) : EffI :=
  .bind (.move t .exile) (fun j => .look (fun g => if j < g.fresh then 1 else 0)
    (fun b => if b = 1 then .seq (markDownE j prof) (.book (pileG j key lookers) (pileG_book j key lookers)) else .prims 0 []))

/-- the face-down exiled cards of the game as FDPiles sees them: recorded with a pile key, still in
exile and still face down -/
def exPiles (g : Game) : List FDPiles.Card :=
  g.dpile.filterMap fun e =>
    if g.objs.any (fun o => o.p.id == e.1 && o.zone == .exile) && (downOf g e.1).isSome then some ⟨e.1, (e.2.1, e.2.2)⟩ else none

/-- 406.3: may player pl look at face-down card i -/
def mayLook (g : Game) (pl i : Nat) : Bool := g.dlook.any (· == (pl, i))

theorem exileFDP_run (g : Game) (t prof key lookers) (h : g.fresh < ((EffI.move t .exile).run g).fresh) :
    (exileFDP t prof key lookers).run g = pileG g.fresh key lookers (turnDown ((EffI.move t .exile).run g) g.fresh prof) := by
  have e : (exileFDP t prof key lookers).run g = ((fun b => if b = 1 then EffI.seq (markDownE g.fresh prof) (.book (pileG g.fresh key lookers) (pileG_book g.fresh key lookers)) else EffI.prims 0 [])
      (if g.fresh < ((EffI.move t .exile).run g).fresh then 1 else 0)).run ((EffI.move t .exile).run g) := rfl
  rw [e, if_pos h]; rfl

/-- 406.4 on the loop: the card just exiled face down is in its pile (it is the new object) -/
theorem exileFDP_in_pile (g : Game) (t prof key lookers) (h : g.fresh < ((EffI.move t .exile).run g).fresh)
    (hz : ((EffI.move t .exile).run g).objs.any (fun o => o.p.id == g.fresh && o.zone == .exile) = true)
    (hd : downOf ((EffI.move t .exile).run g) g.fresh = none) :
    (⟨g.fresh, key⟩ : FDPiles.Card) ∈ FDPiles.pile (exPiles ((exileFDP t prof key lookers).run g)) key := by
  rw [exileFDP_run g t prof key lookers h, turnDown_new _ _ _ hd]
  simp [FDPiles.pile, exPiles, pileG, downOf, hz]

/-- 406.3 on the loop: each named looker may look at the card, and nobody else gains permission -/
theorem exileFDP_look (g : Game) (t prof key lookers) (h : g.fresh < ((EffI.move t .exile).run g).fresh) (pl : Nat) :
    mayLook ((exileFDP t prof key lookers).run g) pl g.fresh = (lookers.any (· == pl) || mayLook ((EffI.move t .exile).run g) pl g.fresh) := by
  rw [exileFDP_run g t prof key lookers h]
  have hd : (turnDown ((EffI.move t .exile).run g) g.fresh prof).dlook = ((EffI.move t .exile).run g).dlook := by
    unfold turnDown; split <;> rfl
  simp only [mayLook, pileG, List.any_append, List.any_map, hd]
  congr 1
  induction lookers with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih, Function.comp]
    by_cases ha : a = pl
    · simp [ha]
    · have h1 : ((a, g.fresh) == (pl, g.fresh)) = false := by simp [ha]
      have h2 : (a == pl) = false := by simp [ha]
      rw [h1, h2]

/-- 406.4 on the loop: a player who may not look at a face-down card can't name it (FDPiles) -/
theorem loop_no_look (g : Game) (pl i rnd : Nat) (h : mayLook g pl i = false) :
    FDPiles.choose (exPiles g) (mayLook g pl) rnd (.card i) = none :=
  FDPiles.no_look_no_card _ _ rnd i h

/-- 406.4 on the loop: choosing a pile gives one of its cards (random index) -/
theorem loop_pile_member (g : Game) (pl rnd : Nat) (k : Nat × Nat) (c : FDPiles.Card)
    (h : FDPiles.choose (exPiles g) (mayLook g pl) rnd (.pile k) = some c) : c ∈ exPiles g ∧ c.key = k :=
  FDPiles.pile_member _ _ rnd k c h

end CR.FaceDownLoop
