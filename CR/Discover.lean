import CR.Choice
import CR.GameValidAll
/-!
# 701.57 Discover N, built from general pieces (GAPS 128); loop context for effects

* Loop context: `Rules.effCtx ap np k e` builds the resolving effect with the active player and
  the seat count of the loop state (`rulesC` passes `s.pos.active`, `R.table.n`). Villainous
  choice (701.55d) uses it, so the APNAP order starts at the real active player.
* Discover N (701.57a): exile cards from the top of your library (`.first` = top card) until you
  exile a nonland card whose mana value is N or less (the CARD's mana value, 701.57c); you may
  cast it without paying its mana cost if the resulting spell's mana value (`smv`, card data:
  X = 0, chosen half, ...) is N or less; if you don't, put it into your hand. The other exiled
  cards go to the bottom in a random order (`EffI.bottom`, key Game.rnd). The card is
  "discovered" (701.57b, Game.disc) whether or not it was cast. The step-by-step "until" is a
  forced 608.2d choice (`EffI.choose` with exactly one possible option: the state of the top
  card). The cast itself is a permission record Game.fcast (the loop consuming it is open).
Every piece is an ordinary EffI, so every whole-game theorem covers discover.
-/
namespace CR.Discover
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Choice

/-! ## the loop context -/

theorem rulesC_eff (s : FC) (R : Rules) (k : Nat × Nat) :
    (rulesC s R).eff k = R.effCtx s.pos.active R.table.n k (effChosen R s.chs s.kicks k s.dvs) := rfl

/-- THEOREM (701.55d, 101.4): a card whose effect is a villainous choice (effCtx) resolves in the
loop as villainous choice from the REAL active player of the loop state over the real seats; when
the active player faces it, they choose and act first -/
theorem villain_loop_active (s : FC) (R : Rules) (y : Nat × Nat) (faces : Nat → Bool) (kc : Nat)
    (f : Game → Nat → Bool) (o : Nat → Nat → EffI)
    (hR : R.effCtx = fun ap np k e => if k = y then villainous np ap faces kc f o else e)
    (ha : s.pos.active < R.table.n) (hf : faces s.pos.active = true) :
    (rulesC s R).eff y = villainous R.table.n s.pos.active faces kc f o ∧
      ((apOrder R.table.n s.pos.active).filter faces).head? = some s.pos.active := by
  refine ⟨by rw [rulesC_eff, hR]; exact if_pos rfl, ?_⟩
  have hn : 0 < R.table.n := by omega
  have e : apOrder R.table.n s.pos.active =
      s.pos.active :: (List.range' 1 (R.table.n - 1)).map (fun i => (s.pos.active + i) % R.table.n) := by
    unfold apOrder
    rw [List.range_eq_range', show R.table.n = (R.table.n - 1) + 1 by omega, List.range'_succ]
    simp [Nat.mod_eq_of_lt ha]
    omega
  rw [e, List.filter_cons_of_pos hf]; rfl

/-! ## a forced choice = a branch on the state -/

theorem find_eq_range (n v : Nat) (hv : v < n) : (List.range n).find? (fun i => i == v) = some v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : v < n
    · rw [ih h]; rfl
    · have : v = n := by omega
      subst this
      have hn : (List.range v).find? (fun i => i == v) = none :=
        List.find?_eq_none.mpr (fun x hx => by simp at hx ⊢; omega)
      rw [hn]; simp

/-- THEOREM (608.2d): when exactly one option is possible it is the one used, whatever the pick -/
theorem forced_pick (g : Game) (pl k d n : Nat) (v : Game → Nat) (hv : v g < n) :
    pickC g pl k false d n (fun g i => i == v g) = v g := by
  unfold pickC; split
  · rename_i h; simp only [Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  · rw [find_eq_range n (v g) hv]; rfl

/-! ## discover -/

/-- the top card of pl's library (the first of pl's library objects) -/
def topOf (g : Game) (pl : Nat) : Option GO := g.objs.find? (isZ .library pl)

/-- 701.57a/c stop condition: nonland, the CARD's mana value ≤ N -/
def hitC (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (o : GO) : Bool := !isLand o.p.name && decide (mv o.p.name ≤ N)

/-- the state of the top card: 0 = no card, 1 = a hit, 2 = a miss -/
def topKind (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (pl : Nat) (g : Game) : Nat :=
  match topOf g pl with
  | none => 0
  | some o => if hitC isLand mv N o then 1 else 2

theorem topKind_lt (isLand : Nat → Bool) (mv : Nat → Nat) (N pl : Nat) (g : Game) : topKind isLand mv N pl g < 3 := by
  unfold topKind; split
  · omega
  · split <;> omega

theorem topKind_hit (isLand : Nat → Bool) (mv : Nat → Nat) (N pl : Nat) (g : Game) (h : topKind isLand mv N pl g = 1) :
    ∃ o, topOf g pl = some o ∧ hitC isLand mv N o = true := by
  unfold topKind at h; split at h
  · cases h
  · rename_i o ho; split at h
    · exact ⟨o, ho, by assumption⟩
    · cases h

/-- the record effects (bookkeeping only) -/
def recDisc (pl : Nat) : Nat → EffI := fun h =>
  .book (fun g => { g with disc := g.disc ++ [(pl, h)] }) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
def grantFree (pl : Nat) : Nat → EffI := fun h =>
  .book (fun g => { g with fcast := g.fcast ++ [(pl, h, some .hand)] }) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)

/-- the exiled misses back into the library (new ids collected), then to the bottom in random order -/
def backE (pl : Nat) : List Nat → List Nat → EffI
  | [], acc => .bottom pl (fun o => acc.contains o.p.id)
  | m :: r, acc => .bind (.move m .library) (fun x => backE pl r (acc ++ [x]))

/-- the discovered card h: recorded; cast for free (only if the resulting spell's MV `smv` ≤ N)
or into the hand; then the misses to the bottom -/
def takeE (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) : EffI :=
  .seq (recDisc pl h)
    (.seq (.choose pl k false 1 2 (fun g i => i != 0 || decide (smv g h ≤ N))
            (fun i => if i == 0 then grantFree pl h else .move h .hand))
      (backE pl ms []))

/-- discover with at most `fuel` exiles (the library size is enough) -/
def digE (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) : Nat → List Nat → EffI
  | 0, ms => backE pl ms []
  | f + 1, ms => .choose pl kb false 0 3 (fun g i => i == topKind isLand mv N pl g) (fun i =>
      if i == 1 then .bind (.first (isZ .library pl) .exile) (takeE pl k N smv ms)
      else if i == 2 then .bind (.first (isZ .library pl) .exile) (fun x => digE pl k kb N isLand mv smv f (ms ++ [x]))
      else backE pl ms [])

/-- 701.57a: discover N for player pl (choice keys k for cast/hand, kb internal) -/
def discover (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (fuel : Nat) : EffI :=
  digE pl k kb N isLand mv smv fuel []

/-- THEOREM (701.57a): the top card is a hit: it is exiled and taken (no further card is exiled) -/
theorem dig_hit (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 1) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g =
      (takeE pl k N smv ms g.fresh).run ((EffI.first (isZ .library pl) .exile).run g) := by
  simp only [digE, EffI.run, forced_pick g pl kb 0 3 (topKind isLand mv N pl) (topKind_lt ..), h]; rfl

/-- THEOREM (701.57a): the top card misses: it is exiled and digging goes on (it joins the misses) -/
theorem dig_miss (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 2) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g =
      (digE pl k kb N isLand mv smv f (ms ++ [g.fresh])).run ((EffI.first (isZ .library pl) .exile).run g) := by
  simp only [digE, EffI.run, forced_pick g pl kb 0 3 (topKind isLand mv N pl) (topKind_lt ..), h]; rfl

/-- THEOREM (701.57a): an empty library ends it: the misses go to the bottom -/
theorem dig_empty (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 0) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g = (backE pl ms []).run g := by
  simp only [digE, EffI.run, forced_pick g pl kb 0 3 (topKind isLand mv N pl) (topKind_lt ..), h]; rfl

/-- THEOREM (701.57b): the card is discovered (recorded) before the cast/hand choice, whatever the
player then does -/
theorem take_records (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) (g : Game) :
    ((recDisc pl h).run g).disc = g.disc ++ [(pl, h)] := rfl

theorem take_first (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) (g : Game) :
    (takeE pl k N smv ms h).run g = (backE pl ms []).run
      ((EffI.choose pl k false 1 2 (fun g i => i != 0 || decide (smv g h ≤ N))
            (fun i => if i == 0 then grantFree pl h else .move h .hand)).run ((recDisc pl h).run g)) := rfl

/-- THEOREM (701.57a, 701.57c): the free cast needs the RESULTING spell's MV ≤ N (checked in the
state at that moment, separate from the card MV of the stop rule); above N the card goes to the
hand whatever the pick -/
theorem too_big_hand (pl k N : Nat) (smv : Game → Nat → Nat) (h : Nat) (g : Game) (hb : N < smv g h) :
    pickC g pl k false 1 2 (fun g i => i != 0 || decide (smv g h ≤ N)) = 1 := by
  have := pick_feasible g pl k 1 2 (fun g i => i != 0 || decide (smv g h ≤ N)) ⟨1, by omega, rfl⟩
  have h2 : ¬ smv g h ≤ N := by omega
  obtain ⟨hl, hf⟩ := this
  revert hl hf; generalize pickC g pl k false 1 2 _ = i; intro hl hf
  simp only [h2, decide_false, Bool.or_false, bne_iff_ne, ne_eq] at hf; omega

/-- THEOREM (701.57a): with the resulting spell's MV ≤ N a pick of "cast" is honoured -/
theorem cast_ok (pl k N : Nat) (smv : Game → Nat → Nat) (h : Nat) (g : Game) (hb : smv g h ≤ N) (hp : g.picks (pl, k) = 0) :
    pickC g pl k false 1 2 (fun g i => i != 0 || decide (smv g h ≤ N)) = 0 := by
  rw [pick_kept g pl k 1 2 false _ (by omega) (.inr (by simp [hp, hb]))]; exact hp

/-- THEOREM (401.4, 701.57a): putting cards on the bottom only reorders: the same objects -/
theorem bottom_same (pl : Nat) (q : GO → Bool) (g : Game) :
    ((EffI.bottom pl q).run g).objs.Perm g.objs := botObjs_perm g pl q

/-- THEOREM (401.4): the cards put on the bottom end up last (below every other card), in the
random order Game.rnd -/
theorem bottom_last (pl : Nat) (q : GO → Bool) (g : Game) :
    ∃ rest, ((EffI.bottom pl q).run g).objs = rest ++
      (g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id)) :=
  ⟨_, rfl⟩

/-- whole game: discover is an EffI -/
theorem discover_valid (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (fuel : Nat) (g : Game) (h : Valid12 g) :
    Valid12 ((discover pl k kb N isLand mv smv fuel).run g) := EffI.valid _ g h

end CR.Discover
