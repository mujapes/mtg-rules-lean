import CR.ObjectNames
import CR.Dig
import CR.ActEv
import CR.CovR93
/-!
# 702.53 transmute, 702.60 ripple, 702.71 transfigure on the loop (R28)

All three resolve as ordinary loop effects (`EffI`), so every whole-game theorem covers them.
Card data (`mv` mana value, `cre` creature card, by card name, like Rules.mv) is a parameter;
every theorem holds for all of it.
* search (701.23): "search your library for a card with property q and put it into zone z" = the
  searcher's 608.2d choice between finding (`.first`: a card with q, the loop's tutor) and failing
  to find (701.23b: a hidden zone, the searcher may fail even if such a card is there): `searchE`
* "then shuffle" (701.24): every library card of the player goes to the bottom in the random order
  of the game (`EffI.bottom pl (fun _ => true)`, key Game.rnd): `shuffleE`
* 702.53a transmute: find a card with the discarded card's mana value n, to the hand (tmE)
* 702.71a transfigure: find a creature card with the sacrificed permanent's mana value n, onto the
  battlefield (tfE)
* 702.60a ripple N: the controller may reveal the top N cards of their library (all of them if
  fewer: topN); every revealed card with the spell's name may be cast without paying its mana cost
  (a free-cast permission, Game.fcast via Dig.grantTo's form, whose unused cards go to the library
  bottom when the window closes); every other revealed card goes to the bottom (rippleE).
  702.60b several instances trigger separately (one trigger per instance, as for every
  triggered ability).
Not modelled here (GAPS 334): activating from the hand with "discard this card" (transmute) and
"sacrifice this permanent" (transfigure) as costs of the loop's activated abilities (Gm.Ab has no
such cost and activation reads a permanent), so n is the effect's parameter; the trigger "when you
cast this spell" of ripple uses the loop's cast trigger like every cast trigger.
-/
namespace CR.KwSearchLoop
open CR CR.Gm CR.GameValid

/-- 701.24 on the loop: all of pl's library cards to the bottom in the game's random order -/
def shuffleE (pl : Nat) : EffI := .seq (.bottom pl (fun _ => true)) (ActEv.actEv 13 pl 1)   -- W3 (701.24e): then the shuffle event, whatever the library size

/-- The set being moved can be empty, stale, or prevented by replacement.
Once those moves finish, the specified library is still shuffled. -/
def shuffleInto (player : Nat) (expected : Zone) (cards : List Nat) : EffI :=
  let moves := cards.eraseDups.foldr (fun id next =>
    .seq (.look (fun g => if (objById g id).any (fun o =>
      o.owner == player && o.zone == expected && o.zone != .library) then 1 else 0)
      (fun present => if present = 1 then .move id .library else .prims 0 [])) next) (.prims 0 [])
  .seq moves (shuffleE player)

/-- The result randomizes each affected library. Multiplicity matters to
triggers even if the same library was shuffled repeatedly in the batch. -/
def shuffleTogetherCore (players : List Nat) : EffI :=
  players.eraseDups.foldr (fun player next => .seq (.bottom player (fun _ => true)) next) (.prims 0 [])

private def shuffleCompletions (players : List Nat) : EffI :=
  players.foldr (fun player next => .seq (ActEv.actEv 13 player 1) next) (.prims 0 [])

def shuffleTogether (players : List Nat) : EffI :=
  .seq (shuffleTogetherCore players) (shuffleCompletions players)

theorem shuffleCompletions_events (players : List Nat) (g : Game) :
    ((shuffleCompletions players).run g).evs =
      g.evs ++ players.map (fun player : Nat => Event.ext ActEv.evTag [13, Int.ofNat player, 1]) := by
  induction players generalizing g with
  | nil => simp [shuffleCompletions, EffI.run, runPrims]
  | cons player rest ih =>
    change ((shuffleCompletions rest).run ((ActEv.actEv 13 player 1).run g)).evs = _
    rw [ih, ActEv.actEv_last _ _ _ _ (by decide)]
    simp [List.append_assoc]

theorem shuffleTogether_events (players : List Nat) (g : Game) :
    ((shuffleTogether players).run g).evs =
      ((shuffleTogetherCore players).run g).evs ++
        players.map (fun player : Nat => Event.ext ActEv.evTag [13, Int.ofNat player, 1]) :=
  shuffleCompletions_events players _

theorem shuffleInto_empty (player : Nat) (expected : Zone) (g : Game) :
    (shuffleInto player expected []).run g = (shuffleE player).run g := rfl

/-- 701.23a/b: pl searches the library for a card with q and puts it into z, or fails to find -/
def searchE (pl k : Nat) (q : GO → Bool) (z : Zone) : EffI :=
  .choose pl k true 1 2 (fun _ _ => true) (fun i => if i == 0 then .first (fun o => isZ .library pl o && q o) z else .prims 0 [])

/-- 702.53a: transmute's effect, n = the mana value of the discarded card -/
def tmE (mv : Nat → Nat) (pl k n : Nat) : EffI :=
  .seq (searchE pl k (fun o => mv o.p.name == n) .hand) (shuffleE pl)

/-- 702.71a: transfigure's effect, n = the mana value of the sacrificed permanent -/
def tfE (mv : Nat → Nat) (cre : Nat → Bool) (pl k n : Nat) : EffI :=
  .seq (searchE pl k (fun o => cre o.p.name && mv o.p.name == n) .battlefield) (shuffleE pl)

/-! ## the search -/

theorem firstTo_pick (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∃ o ∈ l, q o = true ∧ ∃ x ∈ r.1, x.p.id = f ∧ x.zone = z ∧ x.p.name = o.p.name
  | [], _, h => by simp [firstTo] at h
  | x :: xs, r, h => by
    simp only [firstTo] at h
    split at h
    · cases h
      exact ⟨x, List.mem_cons_self, by assumption, _, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨o, ho, hq, y, hy, h1⟩ := firstTo_pick q z f xs r' hr'
      exact ⟨o, List.mem_cons_of_mem _ ho, hq, y, List.mem_cons_of_mem _ hy, h1⟩

theorem entZ_fresh_eq (z : Zone) (g M : Game) : (entZ z g M).fresh = M.fresh := by
  rcases entZ_cases z g M with e | e <;> rw [e] <;> rfl

/-- R30: the entry fix keeps id, zone and name of every object -/
theorem entZ_keep_x (z : Zone) (g M : Game) (x : GO) (hx : x ∈ M.objs) :
    ∃ x' ∈ (entZ z g M).objs, x'.p.id = x.p.id ∧ x'.zone = x.zone ∧ x'.p.name = x.p.name := by
  rcases entZ_cases z g M with e | e <;> rw [e]
  · exact ⟨x, hx, rfl, rfl, rfl⟩
  · exact ⟨entFix _ x, List.mem_map_of_mem hx, by simp, by simp, by unfold entFix; split <;> (try simp only [entO, ↓reduceIte]) <;> rfl⟩

/-- THEOREM (701.23a): when the search finds (choice 0) and changes the game, the card found was
in pl's library with q, and it is now in z as a new object (the next id) with the same name -/
theorem search_found (pl k : Nat) (q : GO → Bool) (z : Zone) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 0)
    (hz : ¬(z = .stack ∨ z = .outside)) (hch : ((searchE pl k q z).run g).fresh ≠ g.fresh) :
    ∃ o ∈ g.objs, isZ .library pl o = true ∧ q o = true ∧
      ∃ x ∈ ((searchE pl k q z).run g).objs, x.p.id = g.fresh ∧ x.zone = z ∧ x.p.name = o.p.name := by
  simp only [searchE, EffI.run, hp] at hch ⊢
  simp only [beq_self_eq_true, if_true, EffI.run, if_neg hz] at hch ⊢
  have hidden (o : GO) :
      (o.zone != .stack && (nbfx z o && (isZ .library pl o && q o))) = true →
        StickerTrace.keepsStickers o.zone = false := by
    intro selected
    simp only [Bool.and_eq_true, isZ, beq_iff_eq] at selected
    rw [selected.2.2.1.1]; rfl
  rw [StickerClock.renewSelected_hidden_source _ _ _ _ hidden, entZ_fresh_eq] at hch
  rw [StickerClock.renewSelected_hidden_source _ _ _ _ hidden]
  unfold moveFirst at hch ⊢; split
  · rename_i hr; rw [hr] at hch; exact absurd rfl hch
  · rename_i r hr
    obtain ⟨o, ho, hq, x, hx, h1⟩ := firstTo_pick _ z g.fresh g.objs r hr
    simp only [Bool.and_eq_true] at hq
    obtain ⟨x', hx', e1, e2, e3⟩ := entZ_keep_x z g (finishFirstMove g z r) x hx
    exact ⟨o, ho, hq.2.2.1, hq.2.2.2, x', hx', e1.trans h1.1, e2.trans h1.2.1, e3.trans h1.2.2⟩

/-- 701.23b: failing to find changes nothing -/
theorem search_fail (pl k : Nat) (q : GO → Bool) (z : Zone) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 1) :
    (searchE pl k q z).run g = g := by
  simp [searchE, EffI.run, hp, runPrims]

/-- THEOREM (701.24a): the shuffle reorders pl's library and nothing else: the objects are a
permutation of the old ones -/
theorem shuffle_perm (pl : Nat) (g : Game) (hidden : NoPublicLibrary g) :
    ((shuffleE pl).run g).objs.Perm g.objs := by
  change ((ActEv.actEv 13 pl 1).run ((EffI.bottom pl (fun _ => true)).run g)).objs.Perm g.objs
  rw [(ActEv.actEv_objs 13 pl 1 _).1]
  rw [bottom_private g pl _ hidden]
  exact botObjs_perm g pl _

/-- 702.53a: transmute = the search to the hand, then the shuffle -/
theorem tm_run (mv : Nat → Nat) (pl k n : Nat) (g : Game) :
    (tmE mv pl k n).run g = (shuffleE pl).run ((searchE pl k (fun o => mv o.p.name == n) .hand).run g) := rfl

/-- THEOREM (702.53a): what transmute finds has the discarded card's mana value and goes to the hand -/
theorem tm_found (mv : Nat → Nat) (pl k n : Nat) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 0)
    (hch : ((searchE pl k (fun o => mv o.p.name == n) .hand).run g).fresh ≠ g.fresh) :
    ∃ o ∈ g.objs, isZ .library pl o = true ∧ mv o.p.name = n ∧
      ∃ x ∈ ((searchE pl k (fun o => mv o.p.name == n) .hand).run g).objs, x.p.id = g.fresh ∧ x.zone = .hand ∧ mv x.p.name = n := by
  obtain ⟨o, ho, hl, hq, x, hx, h1, h2, h3⟩ := search_found pl k _ .hand g hp (by simp) hch
  exact ⟨o, ho, hl, by simpa using hq, x, hx, h1, h2, by rw [h3]; simpa using hq⟩

/-- THEOREM (702.71a): what transfigure finds is a creature card with the sacrificed permanent's
mana value, put onto the battlefield -/
theorem tf_found (mv : Nat → Nat) (cre : Nat → Bool) (pl k n : Nat) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 0)
    (hch : ((searchE pl k (fun o => cre o.p.name && mv o.p.name == n) .battlefield).run g).fresh ≠ g.fresh) :
    ∃ x ∈ ((searchE pl k (fun o => cre o.p.name && mv o.p.name == n) .battlefield).run g).objs,
      x.p.id = g.fresh ∧ x.zone = .battlefield ∧ cre x.p.name = true ∧ mv x.p.name = n := by
  obtain ⟨o, _, _, hq, x, hx, h1, h2, h3⟩ := search_found pl k _ .battlefield g hp (by simp) hch
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact ⟨x, hx, h1, h2, by rw [h3]; exact hq.1, by rw [h3]; exact hq.2⟩

/-! ## 702.60 ripple -/

/-- 702.60a: the top N cards of pl's library (all of them if fewer than N) -/
def topN (g : Game) (pl N : Nat) : List GO := (g.objs.filter (isZ .library pl)).take N

/-- read the ids of the top cards one by one (indices j-1 down to 0), then go on with k -/
def collect (pl N : Nat) (k : List Nat → EffI) : Nat → List Nat → EffI
  | 0, acc => k acc
  | j + 1, acc => .look (fun g => (((topN g pl N)[j]?).map (·.p.id + 1)).getD 0)
      (fun v => collect pl N k j (if v = 0 then acc else acc ++ [v - 1]))

/-- the revealed ids at indices below j, as collect reads them -/
def idsBelow (g : Game) (pl N : Nat) : Nat → List Nat
  | 0 => []
  | j + 1 => (((topN g pl N)[j]?).map (·.p.id)).toList ++ idsBelow g pl N j

/-- 608.2g: free-cast permissions for every revealed card named nm (unused: to the library bottom) -/
def grantHits (pl nm : Nat) (ids : List Nat) : EffI :=
  .book (fun g => { g with fcast := g.fcast ++ ((g.objs.filter (fun o => ids.contains o.p.id && CR.ObjectNames.named g o nm)).map
      fun o => (pl, o.p.id, some .library)) }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 702.60a: the revealed cards: permissions for the hits, the others to the bottom -/
def rippleBody (pl nm : Nat) (ids : List Nat) : EffI :=
  .seq (grantHits pl nm ids)
    (.arrange pl (fun g o => ids.contains o.p.id && !CR.ObjectNames.named g o nm) false (fun g => g.rnd))

/-- 702.60a ripple N of a spell named nm, controlled by pl: "you may reveal" (choice 0 = reveal) -/
def rippleE (pl k N nm : Nat) : EffI :=
  .choose pl k true 1 2 (fun _ _ => true) (fun i => if i == 0 then collect pl N (rippleBody pl nm) N [] else .prims 0 [])

theorem collect_run (pl N : Nat) (k : List Nat → EffI) (g : Game) :
    ∀ j acc, (collect pl N k j acc).run g = (k (acc ++ idsBelow g pl N j)).run g
  | 0, acc => by simp [collect, idsBelow]
  | j + 1, acc => by
    simp only [collect, EffI.run, idsBelow]
    rw [collect_run pl N k g j]
    cases h : (topN g pl N)[j]? <;> simp

theorem idsBelow_mem (g : Game) (pl N x : Nat) :
    ∀ j, x ∈ idsBelow g pl N j ↔ ∃ i < j, ∃ o, (topN g pl N)[i]? = some o ∧ o.p.id = x
  | 0 => by simp [idsBelow]
  | j + 1 => by
    simp only [idsBelow, List.mem_append, idsBelow_mem g pl N x j]
    constructor
    · rintro (h | ⟨i, hi, o, ho, hx⟩)
      · cases e : (topN g pl N)[j]? with
        | none => simp [e] at h
        | some o => simp [e] at h; exact ⟨j, by omega, o, e, h.symm⟩
      · exact ⟨i, by omega, o, ho, hx⟩
    · rintro ⟨i, hi, o, ho, hx⟩
      by_cases hij : i = j
      · subst hij; left; simp [ho, hx]
      · right; exact ⟨i, by omega, o, ho, hx⟩

/-- THEOREM (702.60a): the cards ripple reveals are exactly the top N cards of the library (all of
them when fewer than N) -/
theorem revealed_iff (g : Game) (pl N x : Nat) :
    x ∈ idsBelow g pl N N ↔ ∃ o ∈ topN g pl N, o.p.id = x := by
  rw [idsBelow_mem]
  constructor
  · rintro ⟨i, _, o, ho, hx⟩; exact ⟨o, List.mem_of_getElem? ho, hx⟩
  · rintro ⟨o, ho, hx⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ho
    have hN : (topN g pl N).length ≤ N := by simp [topN]; omega
    exact ⟨i, by omega, o, by simp [List.getElem?_eq_getElem hi, e], hx⟩

/-- 702.60a: at most N cards, and all of the library when it has fewer than N -/
theorem topN_length (g : Game) (pl N : Nat) :
    (topN g pl N).length = min N (g.objs.filter (isZ .library pl)).length := by
  simp [topN, Nat.min_comm]

/-- THEOREM (702.60a): revealing runs the ripple body on exactly the revealed cards -/
theorem ripple_reveal (pl k N nm : Nat) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 0) :
    (rippleE pl k N nm).run g = (rippleBody pl nm (idsBelow g pl N N)).run g := by
  simp only [rippleE, EffI.run, hp, beq_self_eq_true, if_true]
  rw [collect_run]; rfl

/-- 702.60a "you may": not revealing changes nothing -/
theorem ripple_decline (pl k N nm : Nat) (g : Game) (hp : pickC g pl k true 1 2 (fun _ _ => true) = 1) :
    (rippleE pl k N nm).run g = g := by
  simp [rippleE, EffI.run, hp, runPrims]

/-- THEOREM (702.60a): the free-cast permissions ripple grants are exactly for the revealed cards
with the spell's name, each for pl, unused ones to the library (bottom) -/
theorem ripple_grants (pl nm : Nat) (ids : List Nat) (g : Game) (pq : Nat × Nat × Option Zone) :
    pq ∈ ((grantHits pl nm ids).run g).fcast ↔
      pq ∈ g.fcast ∨ ∃ o ∈ g.objs, ids.contains o.p.id = true ∧ CR.ObjectNames.named g o nm = true ∧ pq = (pl, o.p.id, some .library) := by
  simp only [grantHits, EffI.run, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | ⟨o, ⟨ho, hc, hn⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, ho, hc, hn, rfl⟩
  · rintro (h | ⟨o, ho, hc, hn, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨o, ⟨ho, hc, hn⟩, rfl⟩

/-- 702.60a: the bottom step moves revealed cards without the name only; the objects are a
permutation of the old ones (no card leaves the library this way) -/
theorem ripple_bottom_perm (pl nm : Nat) (ids : List Nat) (g : Game) (hidden : NoPublicLibrary g) :
    ((EffI.arrange pl (fun g o => ids.contains o.p.id && !CR.ObjectNames.named g o nm) false
      (fun g => g.rnd)).run g).objs.Perm g.objs := by
  rw [arrange_private _ _ _ _ _ hidden]
  exact arrObjs_perm g pl (fun o => ids.contains o.p.id && !CR.ObjectNames.named g o nm) false g.rnd

/-! ## One library search with several requests, and simultaneous searches -/

structure SearchRequest where
  quality : Option (GO → Bool) := none
  destination : Zone

structure LibrarySearch where
  player : Nat
  owner : Nat
  key : Nat
  requests : List SearchRequest
  extent : Game → Option Nat := fun _ => none

abbrev SearchView := LibrarySearch × List Nat

/-- A configured replacement can restrict which part of a library the
player searches, including a portion of zero cards. -/
def searchView (job : LibrarySearch) (g : Game) : List Nat :=
  let library := g.objs.filter (isZ .library job.owner)
  let visible := (job.extent g).map (fun n => library.take n) |>.getD library
  visible.map (·.p.id)

private def captureSearches (jobs : List LibrarySearch) (use : List SearchView → EffI) : EffI :=
  match jobs with
  | [] => use []
  | job :: rest =>
    ReplGame.lookL (searchView job) fun viewed =>
      captureSearches rest (fun views => use ((job, viewed) :: views))

def searchEvent (searcher owner : Nat) : Event :=
  .ext ActEv.evTag [20, Int.ofNat searcher, Int.ofNat owner]

def recordSearch (searcher owner : Nat) : EffI :=
  .book (fun g => { g with evs := g.evs ++ [searchEvent searcher owner] })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def searchVisibility (views : List SearchView) : List (Nat × Option Nat) :=
  views.flatMap fun (job, ids) => ids.map (fun id => (id, some job.player))

private def readSearchChoices (job : LibrarySearch) (viewed : List Nat)
    (index : Nat) (requests : List SearchRequest) (use : EffI → EffI) : EffI :=
  match requests with
  | [] => use (.prims 0 [])
  | request :: rest =>
    ReplGame.lookL (fun g =>
      let candidates := viewed.filter fun id =>
        (objById g id).any (fun o => request.quality.all (fun qualifies => qualifies o))
      let pick := g.picks (job.player, job.key + index)
      if pick != 0 && candidates.contains (pick - 1) then [pick - 1]
      else if request.quality.isNone then candidates.head?.toList
      else []) fun
      | id :: _ =>
        readSearchChoices job (viewed.erase id) (index + 1) rest (fun moves =>
          use (.seq (.first (fun o => o.p.id == id && isZ .library job.owner o) request.destination) moves))
      | [] => readSearchChoices job viewed (index + 1) rest use

private def planSearches (views : List SearchView) (use : EffI → EffI) : EffI :=
  match views with
  | [] => use (.prims 0 [])
  | (job, viewed) :: rest =>
    readSearchChoices job viewed 0 job.requests fun moves =>
      planSearches rest (fun others => use (.seq moves others))

private def searchOrder (g : Game) (seats active : Nat) (jobs : List LibrarySearch) : List Nat :=
  let actual := jobs.zipIdx.filter (fun (job, _) => liveP g job.player && !job.requests.isEmpty)
  (actual.mergeSort fun a b =>
    decide (triggerOrderKey g seats active a.1.player ≤ triggerOrderKey g seats active b.1.player)).map (·.2)

/-- All players have their private views before reading choices in APNAP
order. Each job searches once, no matter how many requests it contains.
Every choice is made before the chosen cards start moving. -/
def searchLibraries (seats active : Nat) (jobs : List LibrarySearch) : EffI :=
  ReplGame.lookL (fun g => searchOrder g seats active jobs) fun ordered =>
    captureSearches (ordered.filterMap fun i => jobs[i]?) fun views =>
      CovR93.withVisibility (searchVisibility views)
        (.seq (views.foldr (fun (job, _) next => .seq (recordSearch job.player job.owner) next) (.prims 0 []))
          (planSearches views id))

def youSearchLibrary : GPat := fun o event =>
  match event with
  | .ext tag [20, searcher, _] => tag == ActEv.evTag && searcher == (o.p.ctrl : Int)
  | _ => false

theorem recordSearch_event (searcher owner : Nat) (g : Game) :
    ((recordSearch searcher owner).run g).evs = g.evs ++ [searchEvent searcher owner] := rfl

end CR.KwSearchLoop
