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

theorem rulesC_eff (s : FC) (R : Rules) (k : Nat × Nat) (hk : isCasc k = false) :
    (rulesC s R).eff k = protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s k
      (PlayerControl.routeChoices (R.effCtx s.pos.active R.table.n k (spellEffects s R k)))) := by
  simp [rulesC, effLoop, effLoop0, hk]

/-- 702.85a: a cascade key resolves as the engine's cascade (Dig.cascLoop) -/
theorem rulesC_casc (s : FC) (R : Rules) (k : Nat × Nat) (hk : isCasc k = true) :
    (rulesC s R).eff k = protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s k (PlayerControl.routeChoices (Dig.cascLoop R s.cc.c.ps.s.g s.chs k.1))) := by
  simp [rulesC, effLoop, effLoop0, hk]

/-- THEOREM (701.55d, 101.4): a card whose effect is a villainous choice (effCtx) resolves in the
loop as villainous choice from the REAL active player of the loop state over the real seats; when
the active player faces it, they choose and act first -/
theorem villain_loop_active (s : FC) (R : Rules) (y : Nat × Nat) (faces : Nat → Bool) (kc : Nat)
    (f : Game → Nat → Bool) (o : Nat → Nat → EffI)
    (hR : R.effCtx = fun ap np k e => if k = y then villainous np ap faces kc f o else e) (hy : isCasc y = false)
    (ha : s.pos.active < R.table.n) (hf : faces s.pos.active = true) :
    (rulesC s R).eff y = protectSiegeDefeat s.cc.c.ps.s (replaceLoopEffect s y (PlayerControl.routeChoices (villainous R.table.n s.pos.active faces kc f o))) ∧
      ((apOrder R.table.n s.pos.active).filter faces).head? = some s.pos.active := by
  refine ⟨by rw [rulesC_eff _ _ _ hy, hR]; simp, ?_⟩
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
abbrev topOf (g : Game) (pl : Nat) : Option GO := Dig.topOf g pl

/-- 701.57a/c stop condition: nonland, the CARD's mana value ≤ N -/
def hitC (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (o : GO) : Bool := !isLand o.p.name && decide (mv o.p.name ≤ N)

/-- the state of the top card: 0 = no card, 1 = a hit, 2 = a miss (the general Dig.topK) -/
abbrev topKind (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (pl : Nat) (g : Game) : Nat :=
  Dig.topK (hitC isLand mv N) pl g

/-! ### the general dig (shared with cascade) -/

theorem topK_lt (stop : GO → Bool) (pl : Nat) (g : Game) : Dig.topK stop pl g < 3 := by
  unfold Dig.topK; split
  · omega
  · split <;> omega

theorem topK_hit (stop : GO → Bool) (pl : Nat) (g : Game) (h : Dig.topK stop pl g = 1) :
    ∃ o, Dig.topOf g pl = some o ∧ stop o = true := by
  unfold Dig.topK at h; split at h
  · cases h
  · rename_i o ho; split at h
    · exact ⟨o, ho, by assumption⟩
    · cases h

/-- THEOREM (701.57a, 702.85a): the top card is a hit: it is exiled and taken (no further card is exiled) -/
theorem gdig_hit (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI) (f : Nat) (ms : List Nat) (g : Game)
    (h : Dig.topK stop pl g = 1) :
    (Dig.dig pl kb stop take (f + 1) ms).run g = (take ms g.fresh).run ((EffI.first (isZ .library pl) .exile).run g) := by
  simp only [Dig.dig, EffI.run, forced_pick g pl kb 0 3 (Dig.topK stop pl) (topK_lt ..), h]; rfl

/-- THEOREM (701.57a, 702.85a): the top card misses: it is exiled and digging goes on (it joins the misses) -/
theorem gdig_miss (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI) (f : Nat) (ms : List Nat) (g : Game)
    (h : Dig.topK stop pl g = 2) :
    (Dig.dig pl kb stop take (f + 1) ms).run g =
      (Dig.dig pl kb stop take f (ms ++ [g.fresh])).run ((EffI.first (isZ .library pl) .exile).run g) := by
  simp only [Dig.dig, EffI.run, forced_pick g pl kb 0 3 (Dig.topK stop pl) (topK_lt ..), h]; rfl

/-- THEOREM (701.57a, 702.85a): an empty library ends it: the misses go to the bottom -/
theorem gdig_empty (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI) (f : Nat) (ms : List Nat) (g : Game)
    (h : Dig.topK stop pl g = 0) :
    (Dig.dig pl kb stop take (f + 1) ms).run g = (Dig.backE pl ms []).run g := by
  simp only [Dig.dig, EffI.run, forced_pick g pl kb 0 3 (Dig.topK stop pl) (topK_lt ..), h]; rfl

/-! ### discover = the dig with discover's stop rule and take -/

theorem topKind_lt (isLand : Nat → Bool) (mv : Nat → Nat) (N pl : Nat) (g : Game) : topKind isLand mv N pl g < 3 :=
  topK_lt _ pl g

theorem topKind_hit (isLand : Nat → Bool) (mv : Nat → Nat) (N pl : Nat) (g : Game) (h : topKind isLand mv N pl g = 1) :
    ∃ o, topOf g pl = some o ∧ hitC isLand mv N o = true := topK_hit _ pl g h

/-- the record effects (bookkeeping only) -/
def recDisc (pl : Nat) : Nat → EffI := fun h =>
  .book (fun g => { g with disc := g.disc ++ [(pl, h)] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)
abbrev grantFree (pl : Nat) : Nat → EffI := fun h => Dig.grantTo pl h (some .hand)

abbrev backE (pl : Nat) : List Nat → List Nat → EffI := Dig.backE pl

/-- the discovered card h: recorded; cast for free (only if the resulting spell's MV `smv` ≤ N)
or into the hand; then the misses to the bottom -/
def takeE (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) : EffI :=
  .seq (recDisc pl h)
    (.seq (.choose pl k false 1 2 (fun g i => i != 0 || decide (smv g h ≤ N))
            (fun i => if i == 0 then grantFree pl h else .move h .hand))
      (backE pl ms []))

/-- discover with at most `fuel` exiles (the library size is enough): the general dig -/
abbrev digE (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) : EffI :=
  Dig.dig pl kb (hitC isLand mv N) (takeE pl k N smv) f ms

/-- 701.57a: discover N for player pl (choice keys k for cast/hand, kb internal) -/
def discover (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (fuel : Nat) : EffI :=
  digE pl k kb N isLand mv smv fuel []

/-- THEOREM (701.57a): the top card is a hit: it is exiled and taken (no further card is exiled) -/
theorem dig_hit (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 1) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g =
      (takeE pl k N smv ms g.fresh).run ((EffI.first (isZ .library pl) .exile).run g) :=
  gdig_hit pl kb _ _ f ms g h

/-- THEOREM (701.57a): the top card misses: it is exiled and digging goes on (it joins the misses) -/
theorem dig_miss (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 2) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g =
      (digE pl k kb N isLand mv smv f (ms ++ [g.fresh])).run ((EffI.first (isZ .library pl) .exile).run g) :=
  gdig_miss pl kb _ _ f ms g h

/-- THEOREM (701.57a): an empty library ends it: the misses go to the bottom -/
theorem dig_empty (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (f : Nat) (ms : List Nat) (g : Game) (h : topKind isLand mv N pl g = 0) :
    (digE pl k kb N isLand mv smv (f + 1) ms).run g = (backE pl ms []).run g :=
  gdig_empty pl kb _ _ f ms g h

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
theorem bottom_same (pl : Nat) (q : GO → Bool) (g : Game) (hidden : NoPublicLibrary g) :
    ((EffI.bottom pl q).run g).objs.Perm g.objs := by
  change (commitReorder g _ _).objs.Perm g.objs
  rw [commitReorder_private _ _ _ (botObjs_perm _ _ _) hidden]
  exact botObjs_perm g pl _

/-- THEOREM (401.4): the cards put on the bottom end up last (below every other card), in the
random order Game.rnd -/
theorem bottom_last (pl : Nat) (q : GO → Bool) (g : Game) (hidden : NoPublicLibrary g) :
    ∃ rest, ((EffI.bottom pl q).run g).objs = rest ++
      (g.objs.filter (fun o => isZ .library pl o && q o)).mergeSort (fun a b => decide (g.rnd a.p.id ≤ g.rnd b.p.id)) := by
  rw [bottom_private g pl q hidden]
  exact ⟨_, rfl⟩

/-- whole game: discover is an EffI -/
theorem discover_valid (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (fuel : Nat) (g : Game) (h : Valid12 g) :
    Valid12 ((discover pl k kb N isLand mv smv fuel).run g) := EffI.valid _ g h

end CR.Discover
