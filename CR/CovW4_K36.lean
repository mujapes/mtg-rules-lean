import CR.PregameV
import CR.GameMain
/-!
# W4 K36 / K33 / K35: the pregame procedure (CR/PregameV) and the variants' standing pieces
-/
namespace CR.CovW4_K36
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Pregame CR.CZDeck CR.PregameV

/-! ## 103.1: who starts -/

theorem pregameV_active (c : Cfg) (n sh0 ml) (s : FC) :
    (pregameV c n sh0 ml s).pos.active = startOf c % n ∧ (pregameV c n sh0 ml s).cc.c.ps.holder = startOf c % n ∧
    (pregameV c n sh0 ml s).turnNo = 1 := ⟨rfl, rfl, rfl⟩

/-- The first-game chooser selects the opening seat. After a loss the
loser chooses, and after a draw the previous chooser chooses again. -/
theorem pregame_match_start (c : Cfg) (n sh0 ml) (s : FC)
    (hp : c.power = none) (hv : ∀ a, c.v ≠ .archenemy a) :
    (∀ p, c.matchStart = some (.firstGame p) →
      (pregameV c n sh0 ml s).pos.active = c.startChoice p % n) ∧
    (∀ p, c.matchStart = some (.afterLoss p) →
      (pregameV c n sh0 ml s).pos.active = c.startChoice p % n) ∧
    (∀ p, c.matchStart = some (.afterDraw p) →
      (pregameV c n sh0 ml s).pos.active = c.startChoice p % n) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p hm <;> rw [(pregameV_active c n sh0 ml s).1] <;>
    cases h : c.v <;> simp_all [startOf, MatchStart.chooser]

/-- THEOREM (103.1b): in an Archenemy game the archenemy takes the first turn (no Power Play effect) -/
theorem arch_first (c : Cfg) (a : Nat) (hv : c.v = .archenemy a) (hp : c.power = none) (n sh0 ml) (s : FC) :
    (pregameV c n sh0 ml s).pos.active = a % n := by
  show startOf c % n = a % n; simp [startOf, hp, hv]

/-- THEOREM (103.1c): Power Play's controller is the starting player, whatever 103.1 determined (it
applies after that determination, so it also overrides the archenemy) -/
theorem power_first (c : Cfg) (p : Nat) (hp : c.power = some p) (n sh0 ml) (s : FC) :
    (pregameV c n sh0 ml s).pos.active = p % n := by
  show startOf c % n = p % n; simp [startOf, hp]

/-! ## 103.4 / 119.1: starting life -/

theorem setLife_life (c : Cfg) (g : Game) (i : Nat) (hi : i < g.pls.length) :
    ((PregameV.setLife c g).pls[i]?).map (·.life) = some (lifeEntry c g i) := by
  simp [PregameV.setLife, hi]

theorem pregameVG_pls (c : Cfg) (n sh0 ml) (g : Game) :
    (pregameVG c n sh0 ml g).pls = (PregameV.setLife c (pregameHands c n sh0 ml g)).pls := by
  unfold pregameVG pregameSetup; dsimp only; split
  · have hp := setupOpening_fields c n { PregameV.setLife c (pregameHands c n sh0 ml g) with apl := startOf c % n }
    exact (initialPlane_book _ _).2.2.1.trans hp.1
  · have hp := setupOpening_fields c n { PregameV.setLife c (pregameHands c n sh0 ml g) with apl := startOf c % n }
    exact hp.1

/-- THEOREM (103.4, 103.4d, 103.4e, 119.1b, 313.7, 903.7): in an individual-life game each
player's life total is the variant's starting life: two-player Brawl 25, multiplayer
Brawl 30, Commander 40, the archenemy 40, Vanguard 20 plus the vanguard's life modifier, else 20 -/
theorem start_life (c : Cfg) (n sh0 ml) (g : Game) (i : Nat)
    (hs : c.v ≠ .twoHG) (hi : i < (pregameVG c n sh0 ml g).pls.length) :
    ((pregameVG c n sh0 ml g).pls[i]?).map (·.life) = some (life0 c i) := by
  rw [pregameVG_pls] at hi ⊢
  simpa [lifeEntry, hs] using setLife_life c _ i (by simpa [PregameV.setLife] using hi)

/-- 810.11: each configured Giant team member contributes 15 starting life. -/
theorem start_giant_life (c : Cfg) (g : Game) (pl : Nat)
    (hv : c.v = .twoHG) (hs : g.team.isSome = true) :
    teamLife (PregameV.setLife c g) pl = 15 * ((mates g pl).length : Int) := by
  have hmates : mates (PregameV.setLife c g) pl = mates g pl := by
    simp [mates, teamOf, PregameV.setLife]
  unfold teamLife
  rw [hmates]
  have hmap : ((mates g pl).map (fun j =>
      (((PregameV.setLife c g).pls[j]?).map (·.life)).getD 0)) =
      (mates g pl).map (fun _ => (15 : Int)) := by
    apply List.map_congr_left
    intro j hj
    have hi : j < g.pls.length := List.mem_range.mp (List.mem_filter.mp hj).1
    simp [setLife_life c g j hi, lifeEntry, hv, hs]
  rw [hmap]
  have total (xs : List Nat) : (xs.map fun _ => (15 : Int)).sum = 15 * (xs.length : Int) := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih] <;> omega
  exact total _

/-- 103.4a and 810.4: two configured teammates start with 30 life. -/
theorem start_twoHG_team_life (c : Cfg) (g : Game) (pl : Nat)
    (hv : c.v = .twoHG) (hs : g.team.isSome = true) (ht : (mates g pl).length = 2) :
    teamLife (PregameV.setLife c g) pl = 30 := by
  simpa [ht] using start_giant_life c g pl hv hs

/-- The full pregame entry point retains the initialized team total after
the optional supplementary-deck setup. -/
theorem pregame_giant_life (c : Cfg) (n sh0 ml) (g : Game) (pl : Nat)
    (hv : c.v = .twoHG) (hs : (pregameHands c n sh0 ml g).team.isSome = true) :
    shared (pregameVG c n sh0 ml g) = true ∧
      teamLife (pregameVG c n sh0 ml g) pl = 15 * ((mates (pregameHands c n sh0 ml g) pl).length : Int) := by
  unfold pregameVG pregameSetup
  dsimp only
  have base := start_giant_life c _ pl hv hs
  have sharing : shared (PregameV.setLife c (pregameHands c n sh0 ml g)) = true := by
    simp [shared, PregameV.setLife, hv, hs]
  let init := { PregameV.setLife c (pregameHands c n sh0 ml g) with apl := startOf c % n }
  have fields := setupOpening_fields c n init
  have life : teamLife (setupOpening c n init).g pl = teamLife init pl := by
    simp [teamLife, mates, teamOf, fields.1, fields.2.1]
  have mode : shared (setupOpening c n init).g = true := by
    simpa [shared, fields.2.1, fields.2.2] using sharing
  split
  · have book := initialPlane_book (startOf c % n) (setupOpening c n init).g
    have hLife : teamLife (initialPlane (startOf c % n) (setupOpening c n init).g) pl =
        teamLife (setupOpening c n init).g pl := by
      simp [teamLife, mates, teamOf, book.2.2.1, (initialPlane_book (startOf c % n)).team]
    exact ⟨by simpa only [shared, (initialPlane_book (startOf c % n)).team,
      (initialPlane_book (startOf c % n)).tshare] using mode, hLife.trans (life.trans base)⟩
  · exact ⟨mode, life.trans base⟩

/-- 103.4a and 810.4: a configured Two-Headed Giant team starts with 30 shared life. -/
theorem pregame_twoHG_team_life (c : Cfg) (n sh0 ml) (g : Game) (pl : Nat)
    (hv : c.v = .twoHG) (hs : (pregameHands c n sh0 ml g).team.isSome = true)
    (ht : (mates (pregameHands c n sh0 ml g) pl).length = 2) :
    shared (pregameVG c n sh0 ml g) = true ∧ teamLife (pregameVG c n sh0 ml g) pl = 30 := by
  simpa [ht] using pregame_giant_life c n sh0 ml g pl hv hs

theorem life0_2hg (c : Cfg) (h : c.v = .twoHG) (i : Nat) : life0 c i = 30 := by simp [life0, h]
theorem life0_brawl2 (c : Cfg) (h : c.v = .brawl2) (i : Nat) : life0 c i = 25 := by simp [life0, h]
theorem life0_arch (c : Cfg) (a : Nat) (h : c.v = .archenemy a) : life0 c a = 40 := by simp [life0, h]
theorem life0_van (c : Cfg) (h : c.v = .vanguard) (i : Nat) : life0 c i = 20 + c.lmod i := by simp [life0, h]

/-- 103.4d: the completed Brawl setup initializes every seat at the
starting life associated with the configured Brawl variant. -/
theorem pregame_brawl_life (c : Cfg) (n sh0 ml) (g : Game) (i : Nat)
    (hi : i < (pregameVG c n sh0 ml g).pls.length) :
    (c.v = .brawl2 → ((pregameVG c n sh0 ml g).pls[i]?).map (·.life) = some 25) ∧
    (c.v = .brawlM → ((pregameVG c n sh0 ml g).pls[i]?).map (·.life) = some 30) := by
  constructor <;> intro hv <;>
    simpa [life0, hv] using start_life c n sh0 ml g i (by simp [hv]) hi

/-- 103.4e: the completed setup gives the archenemy 40 starting life. -/
theorem pregame_arch_life (c : Cfg) (n sh0 ml) (g : Game) (a : Nat)
    (hv : c.v = .archenemy a) (ha : a < (pregameVG c n sh0 ml g).pls.length) :
    ((pregameVG c n sh0 ml g).pls[a]?).map (·.life) = some 40 := by
  simpa [life0, hv] using start_life c n sh0 ml g a (by simp [hv]) ha

/-! ## 103.5c / 800.6: the free first mulligan -/

/-- THEOREM (103.5c, 800.6): in a multiplayer or Brawl game a player who takes one mulligan puts no
card on the bottom (the first mulligan does not count): the library gets back nothing but the reorder -/
theorem free_first (c : Cfg) (hf : freeMull c = true) (pl : Nat) (o : List Nat) (bot : List Nat) (g : Game) :
    mullsV c pl [o] bot g =
      if handN c pl = 0 then g
      else let kept := runMulliganActions c pl 1 (mullRedraw c pl o (runMulliganActions c pl 0 g))
           bottomNew pl kept.fresh kept := by
  by_cases hz : handN c pl = 0
  · simp [mullsV, mullLimit, hz]
  · have hlt : 1 < handN c pl + 1 := by omega
    simp [mullsV, mullLimit, bottomN, hf, toLibAll, hz, hlt]

theorem first_team_mull_free (c : Cfg) (h : c.v = .twoHG ∨ ∃ a, c.v = .archenemy a) :
    bottomN c 1 = 0 := by
  rcases h with h | ⟨a, h⟩ <;> simp [bottomN, freeMull, h]

theorem paid_mull (c : Cfg) (hf : freeMull c = false) (m : Nat) : bottomN c m = m := by simp [bottomN, hf]

/-! ## 103.2: the zone set-up -/

theorem firstTo_mem_cmd (q : GO → Bool) (z : Zone) (f : Nat) : ∀ (l : List GO) (r : List GO × Event),
    firstTo q z f l = some r → ∃ o ∈ l, q o = true ∧ ∃ x ∈ r.1, x.zone = z ∧ x.cmdr = o.cmdr ∧ x.owner = o.owner
  | [], _, h => by simp [firstTo] at h
  | a :: t, r, h => by
    unfold firstTo at h; split at h
    · injection h with h; subst h
      exact ⟨a, List.mem_cons_self, by assumption, _, List.mem_cons_self, rfl, rfl, rfl⟩
    · cases e : firstTo q z f t with
      | none => rw [e] at h; simp at h
      | some r' =>
        rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨o, ho, hq, x, hx, h1⟩ := firstTo_mem_cmd q z f t r' e
        exact ⟨o, List.mem_cons_of_mem _ ho, hq, x, List.mem_cons_of_mem _ hx, h1⟩

/-- THEOREM (103.2c, 903.6): a commander card in the library goes face up into the command zone, keeping
its commander designation and owner (the zone set-up's commander step) -/
theorem cmdr_to_command (i : Nat) (g : Game) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id = i) (hz : o.zone = .library) :
    ∃ x ∈ (moveFirst (fun o => o.p.id == i && o.zone == .library) .command g).objs,
      x.zone = .command ∧ ∃ y ∈ g.objs, y.p.id = i ∧ x.cmdr = y.cmdr ∧ x.owner = y.owner := by
  unfold moveFirst
  obtain ⟨r, hr, -⟩ := GameMain.firstTo_hit (fun o => o.p.id == i && o.zone == .library) .command g.fresh g.objs
    ⟨o, ho, by simp [hi, hz]⟩
  rw [hr]
  obtain ⟨y, hy, hq, x, hx, h1, h2, h3⟩ := firstTo_mem_cmd _ _ _ _ _ hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  exact ⟨x, hx, h1, y, hy, hq.1, h2, h3⟩

/-- the conspiracy / vanguard step of the zone set-up -/
def g3Of (c : Cfg) (g : Game) : Game :=
  { g with objs := g.objs.map (fun o => if startsInCommand c o then
      { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } } else o) }

/-- THEOREM (103.2e, 315.6, 905.5, 109.4g, 613.7j; 902.6, 313.5, 109.4e, 613.7i): each conspiracy and
vanguard card is put into the command zone controlled by its owner, with the timestamp of the beginning of
the game -/
theorem consp_cmd (c : Cfg) (g : Game) (o : GO) (ho : o ∈ g.objs) (hc : c.consp.any (·.1 == o.p.id) || c.vang.contains o.p.id) :
    ∃ x ∈ (g3Of c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧ x.p.ctrl = x.owner ∧ x.owner = o.owner ∧ x.p.ts = 0 := by
  let x : GO := { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } }
  refine ⟨x, List.mem_map.mpr ⟨o, ho, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  exact if_pos hc

theorem setupZ_eq (c : Cfg) (g : Game) :
    setupZ c g = let g3 := g3Of c (c.cmdrs.foldl (fun g i => moveFirst (fun o => o.p.id == i && o.zone == .library) .command g)
        (setupCompanions c g.pls.length (setupSideboard c g)))
      { g3 with down := g3.down ++ (c.consp.filter (·.2)).map (fun x => fdRow x.1),
                dlook := g3.dlook ++ (g3.objs.filter (fun o => (c.consp.filter (·.2)).any (·.1 == o.p.id))).map (fun o => (o.owner, o.p.id)) } := rfl

/-- THEOREM (702.106a, 905.4a, 315.5b, 315.7): a conspiracy with hidden agenda starts face down (it is in
the face-down record, so it has no abilities, GameTrig.hasAbil) and its owner (its controller) may look at
it (Game.dlook) -/
theorem hidden_down (c : Cfg) (g : Game) (i : Nat) (hc : (i, true) ∈ c.consp) :
    fdRow i ∈ (setupZ c g).down := by
  rw [setupZ_eq]; simp only [List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨(i, true), ⟨hc, rfl⟩, rfl⟩

theorem hidden_look (c : Cfg) (g : Game) (i : Nat) (hc : (i, true) ∈ c.consp) (o : GO)
    (ho : o ∈ (g3Of c (c.cmdrs.foldl (fun g i => moveFirst (fun o => o.p.id == i && o.zone == .library) .command g)
        (setupCompanions c g.pls.length (setupSideboard c g)))).objs)
    (hi : o.p.id = i) : (o.owner, i) ∈ (setupZ c g).dlook := by
  rw [setupZ_eq]; simp only [List.mem_append, List.mem_map, List.mem_filter]
  refine Or.inr ⟨o, ⟨ho, ?_⟩, by rw [hi]⟩
  simp only [List.any_eq_true, List.mem_filter]; exact ⟨(i, true), ⟨hc, rfl⟩, by simp [hi]⟩

/-- THEOREM (103.2a, 100.4): a sideboard card set aside is outside the game -/
theorem side_out (c : Cfg) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (hs : c.side.contains o.p.id = true) (hz : o.zone = .library)
    (hc : startsInCommand c o = false) :
    { o with zone := .outside } ∈ (setupCompanions c g.pls.length (setupSideboard c g)).outside :=
  sideboard_card_outside c g o ho hs hz hc

/-! ## 902.5b: the vanguard maximum hand size on the loop's cleanup -/

/-- THEOREM (902.5b, 313.6, 402.2): with the vanguard maximum hand size, a player is over the maximum (the
cleanup discard applies, 514.1) exactly when they hold more than seven plus their hand modifier -/
theorem van_over (R : Rules) (hm : Nat → Int) (hR : R.maxHand = vanguardMax hm) (g : Game) (pl : Nat) :
    overMax R g pl = decide ((7 + hm pl).toNat < handSize g pl) := by
  simp [overMax, hR, vanguardMax]

end CR.CovW4_K36
