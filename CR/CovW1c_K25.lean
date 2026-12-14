import CR.CovW1b_K25
import CR.CovW1c_K19
import CR.CovR93
/-!
# W1c K25/K10: surveil, explore, shuffling with cards kept out or placed (on the machine)

* surveil N (701.25a/b): freeze the ids of the top N (plus any additional looked-at cards: N is any
  number), move the chosen ones to the graveyard (`EffI.move`, new objects, 400.7), arrange the rest on
  top in the chosen order (`EffI.arrange`).
* explore (701.44a/c): reveal the top card; a land goes to hand, otherwise a +1/+1 counter on the
  explorer and the card may go to the graveyard; the explorer's controller is read with
  `EffDmg.srcK` (wherever it is, else its last known information, 701.44c).
* shuffle with found cards kept out (701.24b) / an object at a fixed position (701.24g): the other
  library cards go to the bottom in the random order (`EffI.bottom`, Game.rnd), then the kept cards
  are put on top in the chosen order (`EffI.arrange`).
Quantified over every game, player, N, choice and random order.
-/
namespace CR.CovW1c_K25
open CR CR.Gm CR.GameValid CR.CovW1_K25 CR.EffDmg

/-! ## surveil -/

/-- move each listed card to the graveyard, in order -/
def toGy : List Nat → EffI
  | [] => .prims 0 []
  | i :: is => .seq (.move i .graveyard) (toGy is)

/-- 701.25a: surveil n by pl: gy = cards pl puts into the graveyard, key = order of the rest on top -/
def surveilCore (pl n : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) : EffI :=
  freeze pl n [] fun ids =>
    .seq (toGy (ids.filter gy)) (.arrange pl (fun _ o => ids.contains o.p.id && !gy o.p.id) true key)

/-- SCHEMA (701.25a/701.25b): after surveilling, the looked-at cards pl chose went to the graveyard
first (one move each, in order), then pl's library is: the other looked-at cards on top in the
chosen order, then every card not looked at in its old order. n is any number, so a surveil that
looks at additional cards (701.25b) is the same shape with those cards among the looked-at ones. -/
theorem surveil_shape (pl n : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) (g : Game) :
    ∃ ids : List Nat, ∃ g1 : Game,
      g1 = (toGy (ids.filter gy)).run g ∧
      (surveilCore pl n gy key).run g = (EffI.arrange pl (fun _ o => ids.contains o.p.id && !gy o.p.id) true key).run g1 ∧
      lib ((surveilCore pl n gy key).run g) pl =
        arrSel g1 pl (fun o => ids.contains o.p.id && !gy o.p.id) (key g1) ++
          (lib g1 pl).filter (fun o => !(ids.contains o.p.id && !gy o.p.id)) := by
  obtain ⟨ids, h⟩ := freeze_run pl (fun ids => .seq (toGy (ids.filter gy))
      (.arrange pl (fun _ o => ids.contains o.p.id && !gy o.p.id) true key)) g n []
  refine ⟨ids, _, rfl, h, ?_⟩
  unfold surveilCore; rw [h]
  show lib ((EffI.arrange pl (fun _ o => ids.contains o.p.id && !gy o.p.id) true key).run ((toGy (ids.filter gy)).run g)) pl = _
  exact arrange_top _ pl _ key

/-- the moves of surveil change no library card's relative order except removing what moved -/
theorem toGy_nil (g : Game) : (toGy []).run g = g := rfl

/-! ## explore -/

/-- the id of the card on top of pl's library and whether it is a land -/
def topLand (g : Game) (c : Nat) : Bool :=
  ((g.objs.find? (·.p.id == c)).map (fun o => o.p.hasType SB.CT.land)).getD false

/-- 701.44a: explorer e (an object id) explores: its controller (read wherever e is, else last known
information, 701.44c) reveals the top card c of their library; a land goes to their hand; otherwise
e gets a +1/+1 counter and the player may (gy, their choice) put c into their graveyard -/
def exploreCore (e : Nat) (gy : Bool) : EffI :=
  .look (fun g => (srcK g e).ctrl) fun pl =>
  .look (fun g => (lib g pl).length) fun available =>
    if available = 0 then .prims e [.plus e 1]
    else .look (fun g => nthId g pl 0) fun c =>
      .look (fun g => if topLand g c then 1 else 0) fun l =>
        .seq (.gen (fun _ o => o) (CovW1b_K25.revealB c) (fun _ => kept_id') (CovW1b_K25.revealB_book c))
          (if l = 1 then .move c .hand
           else .seq (.prims e [.plus e 1]) (if gy then .move c .graveyard else .prims e []))


/-- W3 (701.25a/701.25c/701.25d): surveil = the process, then the surveil event [11, pl, n] (none for surveil 0) -/
def surveilE (pl n : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) : EffI := .seq (surveilCore pl n gy key) (ActEv.actEv 11 pl n)

/-- W3 (701.44a/701.44b): explore = the process, then the explore event [12, explorer, 1] -/
def exploreE (e : Nat) (gy : Bool) : EffI := .seq (exploreCore e gy) (ActEv.actEv 12 e 1)

abbrev ExploreChoice := Nat × Bool

/-- The list supplies each player's order among their own explorations. Read
every explorer's current or last-known controller before choosing the next one. -/
def exploreOrder (n active : Nat) (g : Game) (choices : List ExploreChoice) :
    List (ExploreChoice × Nat) :=
  let key := fun row : ExploreChoice × Nat => triggerOrderKey g n active (srcK g row.1.1).ctrl
  choices.zipIdx.mergeSort fun a b => decide (key a ≤ key b)

def exploreRemaining (n active : Nat) : Nat → List ExploreChoice → EffI
  | 0, _ => .prims 0 []
  | fuel + 1, choices =>
    .look (fun g => ((exploreOrder n active g choices).head?.map Prod.snd).getD 0) fun i =>
      match choices[i]? with
      | some (e, gy) => .seq (exploreE e gy) (exploreRemaining n active fuel (choices.eraseIdx i))
      | none => .prims 0 []

def exploreMany (n active : Nat) (choices : List ExploreChoice) : EffI :=
  exploreRemaining n active choices.length choices

theorem exploreOrder_apnap (n active : Nat) (g : Game) (choices : List ExploreChoice) :
    let key := fun row : ExploreChoice × Nat => triggerOrderKey g n active (srcK g row.1.1).ctrl
    (exploreOrder n active g choices).Pairwise (fun a b => key a ≤ key b) ∧
      (exploreOrder n active g choices).Perm choices.zipIdx := by
  let key := fun row : ExploreChoice × Nat => triggerOrderKey g n active (srcK g row.1.1).ctrl
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have sorted := List.pairwise_mergeSort
    (le := fun a b : ExploreChoice × Nat => decide (key a ≤ key b))
    (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp; omega) choices.zipIdx
  exact sorted.imp (fun hab => of_decide_eq_true hab)

theorem exploreRemaining_first (n active fuel : Nat) (choices : List ExploreChoice) (g : Game)
    (e : Nat) (gy : Bool) (i : Nat)
    (first : (exploreOrder n active g choices).head? = some ((e, gy), i)) :
    (exploreRemaining n active (fuel + 1) choices).run g =
      (exploreRemaining n active fuel (choices.eraseIdx i)).run ((exploreE e gy).run g) := by
  have inOrder : ((e, gy), i) ∈ exploreOrder n active g choices := by
    cases ordered : exploreOrder n active g choices with
    | nil => simp [ordered] at first
    | cons head rest =>
      simp only [ordered, List.head?_cons, Option.some.injEq] at first
      subst head
      exact List.mem_cons_self
  have listed := (exploreOrder_apnap n active g choices).2.subset inOrder
  have chosen := List.mk_mem_zipIdx_iff_getElem?.mp listed
  simp [exploreRemaining, EffI.run, first, chosen]

theorem surveil_run (pl n : Nat) (gy : Nat → Bool) (key : Game → Nat → Nat) (g : Game) :
    (surveilE pl n gy key).run g = (ActEv.actEv 11 pl n).run ((surveilCore pl n gy key).run g) := rfl
theorem explore_run (e : Nat) (gy : Bool) (g : Game) :
    (exploreE e gy).run g = (ActEv.actEv 12 e 1).run ((exploreCore e gy).run g) := rfl

theorem revealB_run (c : Nat) (g : Game) :
    (EffI.gen (fun _ o => o) (CovW1b_K25.revealB c) (fun _ => kept_id') (CovW1b_K25.revealB_book c)).run g = CovW1b_K25.revealB c g := by
  show genRun _ _ g = _
  unfold genRun CovW1b_K25.revealB; rw [map_id']

/-- SCHEMA (701.44a, 701.44c): exploring reveals the top card of the library of the explorer's
controller (the explorer as it is, or its last known information if it left the battlefield); a
revealed land is put into that player's hand; any other card gives the explorer a +1/+1 counter and
then goes to the graveyard or stays on top, as the player chose -/
theorem explore_shape (e : Nat) (gy : Bool) (g : Game)
    (cards : lib g (srcK g e).ctrl ≠ []) :
    let pl := (srcK g e).ctrl
    let c := nthId g pl 0
    let g1 := CovW1b_K25.revealB c g
    (c, none) ∈ g1.rvl ∧
    (topLand g c = true → (exploreCore e gy).run g = (EffI.move c .hand).run g1) ∧
    (topLand g c = false → (exploreCore e gy).run g =
        (if gy then EffI.move c .graveyard else EffI.prims e []).run (prim e g1 (.plus e 1))) := by
  refine ⟨by simp [CovW1b_K25.revealB], ?_, ?_⟩
  · intro hl
    simp [exploreCore, EffI.run, cards, hl, genRun, CovW1b_K25.revealB, map_id']
  · intro hl
    simp [exploreCore, EffI.run, cards, hl, genRun, CovW1b_K25.revealB, map_id', runPrims]

/-- An empty library cannot supply a card to reveal, but the explorer gets
the counter and the enclosing explore effect still emits its event. -/
theorem explore_empty_library (e : Nat) (gy : Bool) (g : Game)
    (empty : lib g (srcK g e).ctrl = []) :
    (exploreE e gy).run g = (ActEv.actEv 12 e 1).run (prim e g (.plus e 1)) := by
  simp [exploreE, exploreCore, EffI.run, empty, runPrims]

/-! ## shuffles with cards kept out / placed -/

theorem bot_lib (g : Game) (pl : Nat) (q : GO → Bool) :
    lib ((EffI.bottom pl q).run g) pl = (lib g pl).filter (fun o => !q o) ++
      ((g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id))) := by
  show (botObjs g pl q).filter (isZ .library pl) = _
  unfold botObjs lib
  rw [List.filter_append, filter_sorted_all]
  · congr 1; rw [List.filter_filter, List.filter_filter]; congr 1; funext o
    cases isZ .library pl o <;> cases q o <;> rfl
  · intro x hx; simp only [List.mem_filter, Bool.and_eq_true] at hx; exact hx.2.1

/-- SCHEMA (701.24b, 701.24g): shuffling a library while some cards are kept out of the shuffle (found
cards put back in a certain position, or an object put into a position at the same time) = the
other cards in random order, with the kept cards on top in the chosen order: pl's library afterwards
is (kept cards, chosen order) ++ (every other card of that library in the random order) -/
theorem shuffle_keep_top (pl : Nat) (keep : GO → Bool) (key : Game → Nat → Nat) (g : Game) :
    let g1 := (EffI.bottom pl (fun o => !keep o)).run g
    lib ((EffI.seq (.bottom pl (fun o => !keep o)) (.arrange pl (fun _ o => keep o) true key)).run g) pl =
      arrSel g1 pl keep (key g1) ++
        (g.objs.filter (fun o => isZ .library pl o && !keep o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id)) := by
  intro g1
  show lib ((EffI.arrange pl (fun _ o => keep o) true key).run g1) pl = _
  rw [arrange_top g1 pl (fun _ o => keep o) key, bot_lib]
  congr 1
  rw [List.filter_append, List.filter_filter]
  have e1 : (lib g pl).filter (fun a => !keep a && !!keep a) = [] := by
    rw [List.filter_eq_nil_iff]; intro x _; cases keep x <;> simp
  rw [e1, List.nil_append]
  apply filter_sorted_all
  intro x hx; simp only [List.mem_filter, Bool.and_eq_true] at hx; simp [hx.2.2]


/-- SCHEMA (701.44c): if the explorer is no longer on the battlefield (gone from the game's objects), its
last known information decides who controlled it: that player reveals the top card of their library,
and the rest of the action follows as in explore_shape -/
theorem explore_lki (e : Nat) (gy : Bool) (g : Game) (hg : g.objs.find? (·.p.id == e) = none) (p : SB.Perm)
    (hl : g.lki.reverse.find? (·.id == e) = some p) :
    (srcK g e).ctrl = p.ctrl ∧
    (lib g p.ctrl ≠ [] → topLand g (nthId g p.ctrl 0) = true →
      (exploreCore e gy).run g = (EffI.move (nthId g p.ctrl 0) .hand).run (CovW1b_K25.revealB (nthId g p.ctrl 0) g)) := by
  have hk : srcK g e = p := by rw [CovW1c_K19.srcK_gone g e hg, hl]; rfl
  refine ⟨by rw [hk], fun cards ht => ?_⟩
  have := (explore_shape e gy g (by simpa only [hk] using cards)).2.1
  simp only [hk] at this
  exact this ht


/-- SCHEMA (701.22b): scrying 0 is no scry at all: the game is unchanged (no card moved or reordered,
no event, so nothing that triggers on scrying can trigger) -/
theorem scry_zero (pl : Nat) (bot : Nat → Bool) (key : Game → Nat → Nat) (g : Game) :
    (scryE pl 0 bot key).run g = g := by
  show (EffI.arrange pl (fun _ o => ([] : List Nat).contains o.p.id && bot o.p.id) false key).run
    ((EffI.arrange pl (fun _ o => ([] : List Nat).contains o.p.id && !bot o.p.id) true key).run g) = g
  have h : ∀ (tp : Bool) (b : Nat → Bool) (g' : Game),
      (EffI.arrange pl (fun _ o => ([] : List Nat).contains o.p.id && b o.p.id) tp key).run g' = g' := by
    intro tp b g'
    show { g' with objs := arrObjs g' pl _ tp (key g') } = g'
    have e1 : g'.objs.filter (fun o => isZ .library pl o && (([] : List Nat).contains o.p.id && b o.p.id)) = [] :=
      List.filter_eq_nil_iff.mpr (fun o _ => by simp)
    have e2 : g'.objs.filter (fun o => !(isZ .library pl o && (([] : List Nat).contains o.p.id && b o.p.id))) = g'.objs :=
      List.filter_eq_self.mpr (fun o _ => by simp)
    unfold arrObjs arrSel; rw [e1, e2]; cases tp <;> simp
  rw [h true (fun i => !bot i), h false bot]

/-! ## 701.22c: simultaneous scry -/

abbrev ScryView := Nat × List Nat

def scryOrder (n active : Nat) (amount : Nat → Nat) (g : Game) : List Nat :=
  ((List.range n).filter fun player => liveP g player && amount player != 0).mergeSort
    fun a b => decide (triggerOrderKey g n active a ≤ triggerOrderKey g n active b)

private def captureScry (amount : Nat → Nat) (players : List Nat)
    (use : List ScryView → EffI) : EffI :=
  match players with
  | [] => use []
  | player :: rest =>
    ReplGame.lookL (fun g => ((lib g player).take (amount player)).map (·.p.id)) fun cards =>
      captureScry amount rest (fun views => use ((player, cards) :: views))

/-- One private-look record for every viewed card. No library has been
reordered when these looks or the following choices are read. -/
def scryViews (views : List ScryView) : EffI :=
  views.foldr (fun (player, cards) next => .seq (CovR93.lookE player cards) next) (.prims 0 [])

private abbrev ScryPlacement := Nat × Bool × Nat

private def arrangeScry (player : Nat) (placements : List ScryPlacement) : EffI :=
  let selected (bottom : Bool) (_ : Game) (o : GO) :=
    placements.any fun (id, down, _) => id == o.p.id && down == bottom
  let order (_ : Game) (id : Nat) :=
    ((placements.find? (·.1 == id)).map (·.2.2)).getD 0
  .seq (.arrange player (selected false) true order) (.arrange player (selected true) false order)

private def decideScryCards (bottom : Nat → Nat → Game → Bool)
    (key : Nat → Nat → Game → Nat) (player : Nat) (cards : List Nat)
    (use : List ScryPlacement → EffI) : EffI :=
  match cards with
  | [] => use []
  | id :: rest =>
    .look (fun g => if bottom player id g then 1 else 0) fun down =>
      .look (key player id) fun order =>
        decideScryCards bottom key player rest (fun chosen => use ((id, down == 1, order) :: chosen))

private def decideScryViews (bottom : Nat → Nat → Game → Bool)
    (key : Nat → Nat → Game → Nat) (views : List ScryView)
    (use : List (Nat × List ScryPlacement) → EffI) : EffI :=
  match views with
  | [] => use []
  | (player, cards) :: rest =>
    decideScryCards bottom key player cards fun chosen =>
      decideScryViews bottom key rest (fun others => use ((player, chosen) :: others))

/-- Freeze every viewed card, reveal the private looks, and make all
choices in APNAP order. The arrangements affect disjoint libraries and
produce no intermediate game event. Completion events follow the batch. -/
def scryTogether (n active : Nat) (amount : Nat → Nat)
    (bottom : Nat → Nat → Game → Bool) (key : Nat → Nat → Game → Nat) : EffI :=
  ReplGame.lookL (scryOrder n active amount) fun players =>
    captureScry amount players fun views =>
      CovR93.withVisibility (views.flatMap fun (player, cards) => cards.map (fun card => (card, some player)))
        (decideScryViews bottom key views fun choices =>
        .seq (choices.foldr (fun (player, chosen) next => .seq (arrangeScry player chosen) next) (.prims 0 []))
          (players.foldr (fun player next => .seq (ActEv.actEv 10 player (amount player)) next) (.prims 0 [])))

theorem scryViews_records (views : List ScryView) (g : Game) :
    (scryViews views).run g =
      { g with rvl := g.rvl ++ views.flatMap fun (player, cards) => cards.map (fun card => (card, some player)) } := by
  induction views generalizing g with
  | nil => simp [scryViews, EffI.run, runPrims]
  | cons view rest ih =>
    obtain ⟨player, cards⟩ := view
    change (scryViews rest).run (CovR93.lookG player cards g) = _
    rw [ih]
    simp [CovR93.lookG, List.append_assoc]

theorem scryOrder_apnap (n active : Nat) (amount : Nat → Nat) (g : Game) :
    (scryOrder n active amount g).Pairwise
      (fun a b => triggerOrderKey g n active a ≤ triggerOrderKey g n active b) := by
  let k := triggerOrderKey g n active
  unfold scryOrder
  have ordered := List.pairwise_mergeSort (le := fun a b => decide (k a ≤ k b))
    (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp; omega)
    ((List.range n).filter fun player => liveP g player && amount player != 0)
  exact ordered.imp (fun h => of_decide_eq_true h)

end CR.CovW1c_K25
