import CR.KwTrigRes
/-!
# W3 K15: Sagas on the machine: the lore-counter turn-based action and chapter abilities

W3 hub: entering the active player's precombat main phase, the loop's step entry (entW0) puts a lore
counter on each Saga that player controls with one or more chapter abilities (GameValidAllP1.loreG:
live chapter instances in kwP6, flag kwChapter) and logs one event per Saga, Event.ext loreTag
[id, lore before, lore after] (loreEvs), which the step-begin collection (begT) reads with the begin
event. A chapter symbol {rN} is a keyword instance (kwChapter, N): the table row `chapterT` triggers
it when the lore count of its Saga went from below N to at least N (715.2b).
-/
namespace CR.CovW3_K15
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.KwTrigGen CR.KwTrigRes

/-- 715.2b: "{rN} — [effect]" means "when one or more lore counters are put onto this Saga, if the
number of lore counters on it was less than N and became at least N, [effect]" -/
private def chapterCrossing (o : GO) (n : Nat) : Event → Option Nat
  | .ext t [i, b, a] =>
    if t == loreTag && i == (o.p.id : Int) && decide (b < (n : Int)) && decide ((n : Int) ≤ a) then
      some o.p.id
    else none
  | _ => none

private def readAhead (v : GV) (id : Nat) : Bool := (v.kw id).any (·.1 == 245)

/-- 702.155a: during this permanent's entry turn, a chapter ability can
trigger only when the recorded resulting count matches its chapter. -/
def readAheadAllows (v : GV) (id chapter : Nat) (after : Int) : Bool :=
  !readAhead v id || !(v.ext battlefieldEntryTag).contains [(id : Int), (v.cleanups : Int)] ||
    (chapter : Int) == after

private def entryChapter (v : GV) (o : GO) (n id : Nat) : Option Nat :=
  if id == o.p.id && n != 0 && decide (n ≤ o.p.lore) &&
     (!readAhead v id || n == o.p.lore) then
    some id
  else none

/-- Entry events refer to the final entering object and its starting lore.
Later lore events carry their own resulting counts. -/
def chapterT : KT := { flag := kwChapter, pat := fun v o n e => match e with
  | .zone _ id _ .battlefield | .created id => entryChapter v o n id
  | .ext _ [_, _, count] => if readAheadAllows v o.p.id n count then chapterCrossing o n e else none
  | _ => none }

theorem chapter_entry_readAhead (v : GV) (o : GO) (n : Nat)
    (active : (v.kw o.p.id).any (·.1 == 245) = true) (different : n ≠ o.p.lore) :
    chapterT.pat v o n (.created o.p.id) = none := by
  simp [chapterT, entryChapter, readAhead, active, different]

theorem chapter_readAhead_entryTurn (v : GV) (o : GO) (n : Nat) (before after : Int)
    (active : (v.kw o.p.id).any (·.1 == 245) = true)
    (entered : [(o.p.id : Int), (v.cleanups : Int)] ∈ v.ext battlefieldEntryTag)
    (different : (n : Int) ≠ after) :
    chapterT.pat v o n (.ext loreTag [(o.p.id : Int), before, after]) = none := by
  simp [chapterT, readAheadAllows, readAhead, active, entered, different]

/-- THEOREM (715.2, 715.2b, 107.15): a chapter instance N of a Saga triggers exactly on a lore event of
that Saga whose count went from below N to at least N -/
theorem chapter_iff (o : GO) (n : Nat) (e : Event) (x : Nat) :
    chapterCrossing o n e = some x ↔ ∃ b a : Int, e = .ext loreTag [(o.p.id : Int), b, a] ∧ b < n ∧ (n : Int) ≤ a ∧ x = o.p.id := by
  simp only [chapterCrossing]; split
  · rename_i t i b a; constructor
    · intro h; split at h
      · rename_i hc; simp at h hc; subst h; obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := hc; exact ⟨b, a, rfl, h1, h2, rfl⟩
      · cases h
    · rintro ⟨b', a', hh, h1, h2, rfl⟩; simp at hh; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; simp [h1, h2]
  · constructor
    · intro h; cases h
    · rintro ⟨b, a, rfl, _⟩; rename_i hh; exact absurd rfl (hh loreTag (o.p.id : Int) b a)

/-- THEOREM (505.4, 703.4f, 715.3c, 715.3): entering the active player's precombat main phase, the
turn-based action puts one lore counter on each Saga they control with one or more chapter abilities
(and on nothing else), logs one lore event per such Saga, and uses no stack (stack and waiting list
untouched) -/
theorem lore_tba (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .main1)
    (htb : R.tba.ok p (loreG p s.g) p.active = false) :
    entW0 R X p s = { s with g := loreG p s.g } ∧
    (loreG p s.g).objs = s.g.objs.map (fun o => if sagaOn s.g p.active o then { o with p := { o.p with lore := o.p.lore + 1 } } else o) ∧
    (loreG p s.g).evs = s.g.evs ++ (s.g.objs.filter (sagaOn s.g p.active)).map
      (fun o => Event.ext loreTag [(o.p.id : Int), (o.p.lore : Int), ((o.p.lore + 1 : Nat) : Int)]) ∧
    (entW0 R X p s).stack = s.stack ∧ (entW0 R X p s).pend = s.pend := by
  have e0 : entW0 R X p s = { s with g := loreG p s.g } := by
    simp [entW0, h, enterPDN, enter, dnEnter, tbaG, htb]
  refine ⟨e0, by simp [loreG, h], by simp [loreG, loreEvs, h], by rw [e0], by rw [e0]⟩

/-- THEOREM (505.4, 715.3c): no other step puts lore counters -/
theorem lore_only_main (p : TurnPos) (g : Game) (h : p.step ≠ .main1) : loreG p g = g ∧ loreEvs p g = [] := by
  simp [loreG, loreEvs, h]

/-- a table trigger on one of the extra events handed to the step-begin collection (the turn-based
action's events: phasing 603.10b, lore counters 715.2b) is put into the waiting list -/
theorem kt_begT_more (abil : GO → List GPat) (p : TurnPos) (s : WG) (fx : Game → List (Waiting (Nat × Nat) → Nat))
    (once : (Nat × Nat) → Bool) (mo : List Event) (w : Waiting (Nat × Nat)) (e : Event) (he : e ∈ mo)
    (hw : w ∈ tabFires s.g e) (ho : once w.ab = false) :
    w ∈ (begT abil p s fx once mo).pend := by
  have hf : w ∈ fires abil s.g s.g e := by
    unfold fires sourceFires
    have : lookIn s.g s.g e = s.g := by simp [lookIn]
    rw [this]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  have hc : w ∈ collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo) :=
    List.mem_flatMap.mpr ⟨e, List.mem_cons_of_mem _ he, hf⟩
  unfold begT
  exact List.mem_append_right _ (TrigMulti.more_keeps _ _ w
    (TrigMulti.onceT_keeps _ _ _ w (List.mem_append_left _ hc) (.inl ho)))

/-- THEOREM (715.2b, 505.4, 603.2, 603.3): on the loop, at the beginning of the precombat main phase a
Saga controlled by the active player, with lore count N - 1 and a chapter instance N (live, face up,
table row j = chapterT), triggers that chapter ability as the lore counter goes on: the trigger is in
the waiting list when the step's priority is given (unless "only once each turn") -/
theorem chapter_on_main (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (hm : p.step = .main1)
    (o : GO) (ho : o ∈ s.g.objs) (hs : sagaOn s.g p.active o = true)
    (o' : GO) (ho' : o' ∈ (entW0 R X p s).g.objs) (hid : o'.p.id = o.p.id) (hz : o'.zone = .battlefield)
    (hd : downNow (entW0 R X p s).g o'.p.id = false) (j : Nat) (ht : (entW0 R X p s).g.kwT[j]? = some chapterT)
    (hc : (kwChapter, o.p.lore + 1) ∈ kwP6 (entW0 R X p s).g o')
    (hon : R.tonce (o'.p.id, kwKey j (o.p.lore + 1) o'.p.ctrl o'.p.id) = false) :
    (⟨o'.p.ctrl, (o'.p.id, kwKey j (o.p.lore + 1) o'.p.ctrl o'.p.id)⟩ : Waiting (Nat × Nat)) ∈ (entW R X p s).pend := by
  have he : Event.ext loreTag [(o.p.id : Int), (o.p.lore : Int), ((o.p.lore + 1 : Nat) : Int)] ∈ phEvs p s.g ++ loreEvs p s.g := by
    refine List.mem_append_right _ ?_
    simp only [loreEvs, hm, if_true]
    exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, hs⟩, rfl⟩
  have hx : chapterT.pat (entW0 R X p s).g.view o' (o.p.lore + 1) (Event.ext loreTag [(o.p.id : Int), (o.p.lore : Int), ((o.p.lore + 1 : Nat) : Int)]) = some o'.p.id := by
    have allowed : readAheadAllows (entW0 R X p s).g.view o'.p.id (o.p.lore + 1) ((o.p.lore + 1 : Nat) : Int) = true := by
      simp [readAheadAllows]
    simp only [chapterT, allowed, if_true]
    rw [chapter_iff]; exact ⟨_, _, by rw [hid], by omega, by omega, rfl⟩
  have hk := kt_fires_mem _ _ o' ho' hd (by simp [triggerFacePublic, hz, publicZ]) j chapterT ht hz _ hc _ hx (by simp [triggerEventInRange])
  rw [trigCtl_bf o' hz] at hk
  unfold entW queueStateTriggers
  apply List.mem_append_left
  exact kt_begT_more R.abil p _ R.tmore R.tonce _ _ _ (by simpa [entryFaceTurnEvents, hm, List.append_assoc] using List.mem_append_left (stepTbaEvents R X p s.g) he)
    (List.mem_append_left _ hk) hon

/-- THEOREM (715.2c): "{rN1}, {rN2} — [effect]" is two chapter instances: each triggers on its own
crossing; when one lore event crosses both, both trigger (separately) -/
theorem two_chapters (g : Game) (e : Event) (o : GO) (ho : o ∈ g.objs) (hd : downNow g o.p.id = false)
    (hz : o.zone = .battlefield) (j : Nat) (ht : g.kwT[j]? = some chapterT) (n1 n2 : Nat)
    (h1 : (kwChapter, n1) ∈ kwP6 g o) (h2 : (kwChapter, n2) ∈ kwP6 g o) (b a : Int)
    (he : e = .ext loreTag [(o.p.id : Int), b, a]) (c1 : b < n1 ∧ (n1 : Int) ≤ a) (c2 : b < n2 ∧ (n2 : Int) ≤ a)
    (ra1 : readAheadAllows g.view o.p.id n1 a = true) (ra2 : readAheadAllows g.view o.p.id n2 a = true) :
    (⟨trigCtl o, (o.p.id, kwKey j n1 (trigCtl o) o.p.id)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e ∧
    (⟨trigCtl o, (o.p.id, kwKey j n2 (trigCtl o) o.p.id)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e := by
  have matchesChapter (n : Nat) (before : b < n) (after : (n : Int) ≤ a)
      (allowed : readAheadAllows g.view o.p.id n a = true) :
      chapterT.pat g.view o n e = some o.p.id := by
    rw [he]
    simp only [chapterT, allowed, if_true]
    exact (chapter_iff o n _ _).mpr ⟨b, a, rfl, before, after, rfl⟩
  exact ⟨kt_fires_mem g e o ho hd (by simp [triggerFacePublic, hz, publicZ]) j chapterT ht hz n1 h1 _ (matchesChapter n1 c1.1 c1.2 ra1) (by simp [he, triggerEventInRange]),
    kt_fires_mem g e o ho hd (by simp [triggerFacePublic, hz, publicZ]) j chapterT ht hz n2 h2 _ (matchesChapter n2 c2.1 c2.2 ra2) (by simp [he, triggerEventInRange])⟩

/-- 715.2a: the natural number encoded by a chapter symbol remains the
parameter of the corresponding waiting ability. -/
theorem chapter_number_retained (g : Game) (o : GO) (e : Event) (row number : Nat)
    (present : o ∈ g.objs) (faceUp : downNow g o.p.id = false)
    (battlefield : o.zone = .battlefield) (registered : g.kwT[row]? = some chapterT)
    (chapter : (kwChapter, number) ∈ kwP6 g o)
    (fired : chapterT.pat g.view o number e = some o.p.id)
    (within : triggerEventInRange g o e = true)
    (rowFits : row < 64) (numberFits : number < 1024) (seatFits : trigCtl o < 64) :
    ∃ w ∈ ktFires g e, w.ab.1 = o.p.id ∧ ktP w.ab = number := by
  refine ⟨_, kt_fires_mem g e o present faceUp (by simp [triggerFacePublic, battlefield, publicZ]) row chapterT registered battlefield number chapter _ fired within,
    rfl, ?_⟩
  exact (kwKey_dec o.p.id row number (trigCtl o) o.p.id rowFits numberFits seatFits).2.2.2.2.1

/-- 715.1a: an ordinary printed trigger on a Saga creature uses its
own ability index. Its matching condition does not use chapter
crossing or the chapter table. -/
theorem saga_creature_printed_trigger (abil : GO → List GPat) (pre post : Game)
    (e : Event) (source : GO) (index : Nat) (pat : GPat)
    (present : source ∈ (lookIn pre post e).objs) (battlefield : onBf source = true)
    (within : triggerEventInRange (lookIn pre post e) source e = true)
    (printed : (abil source)[index]? = some pat)
    (active : trigHas (lookIn pre post e) source index = true) (matched : pat source e = true) :
    let key := (source.p.id, 2 * index + 2)
    (⟨source.p.ctrl, key⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e ∧ isKT key = false := by
  constructor
  · unfold fires sourceFires
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨source, present, ?_⟩)
    simp only [hasAbil, battlefield, Bool.true_or, Bool.true_and, within, ite_true]
    refine List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨index, List.mem_range.mpr (List.getElem?_eq_some_iff.mp printed).1, ?_⟩)
    simp [printed, active, matched]
  · simp [isKT]

end CR.CovW3_K15
