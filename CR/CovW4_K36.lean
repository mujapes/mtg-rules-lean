import CR.PregameV
import CR.GameMain
import CR.StartHand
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

/-- 103.1a: in shared-turn setup, the starting seat represents its team.
Every live member of that team is active on the opening turn. -/
theorem pregame_starting_team (c : Cfg) (n sh0 ml) (s : FC) (pl : Nat)
    (ht : teamTurns (pregameV c n sh0 ml s).cc.c.ps.s.g = true)
    (hl : ((pregameV c n sh0 ml s).cc.c.ps.s.g.pls[pl]?).any (fun p => !p.lost) = true) :
    let first := pregameV c n sh0 ml s
    seatAllowed first.cc.c.ps.s.g first.pos.active pl = true ↔
      teamOf first.cc.c.ps.s.g (startOf c % n) = teamOf first.cc.c.ps.s.g pl :=
  seatAllowed_shared_iff _ _ _ ht hl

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

/-- 903.12h: the live player records use the usual non-commander
loss conditions in both two-player and multiplayer Brawl. -/
theorem pregame_brawl_loss_check (c : Cfg) (n sh0 ml) (g : Game) (seat : Nat)
    (brawl : c.v = .brawl2 ∨ c.v = .brawlM) (p : SB.Pl)
    (h : (pregameVG c n sh0 ml g).pls[seat]? = some p) :
    SB.loses p = (!p.lost && (decide (p.life ≤ 0) || p.drewEmpty || decide (10 ≤ p.poison))) := by
  rw [pregameVG_pls] at h
  rcases brawl with brawl | brawl <;> simp [PregameV.setLife, brawl] at h <;>
    obtain ⟨_, _, _, rfl⟩ := h <;> simp [SB.loses]

/-- 904.13b: the archenemy and the opposing team each start with 60 life.
Only one player on each team holds the initial contribution to that total. -/
theorem commander_archenemy_team_life (c : Cfg) (g : Game) (arch player : Nat)
    (variant : c.v = .archenemy arch) (mode : c.commanderArchenemy = true)
    (seats : 2 ≤ g.pls.length) (ha : arch < g.pls.length) (hp : player < g.pls.length) :
    lifeV (PregameV.setLife c (setupTeams c g)) player = 60 := by
  let initial := PregameV.setLife c (setupTeams c g)
  let opponent := if arch = 0 then 1 else 0
  let contributor := if player = arch then arch else opponent
  have hn : initial.pls.length = g.pls.length := by
    simp [initial, PregameV.setLife, setupTeams, variant]
  have teams (j : Nat) : teamOf initial j = if j = arch then 0 else 1 := by
    simp [initial, PregameV.setLife, setupTeams, variant, teamOf]
  have singleOpponent : opponent ≠ arch := by
    dsimp [opponent]; split <;> omega
  have opponentSeated : opponent < g.pls.length := by
    dsimp [opponent]; split <;> omega
  have contributes : contributor ∈ mates initial player := by
    simp only [mates, List.mem_filter, List.mem_range, hn, beq_iff_eq, teams]
    by_cases same : player = arch <;>
      simp [contributor, same, ha, opponentSeated, singleOpponent]
  have lives (j : Nat) (hj : j ∈ mates initial player) :
      ((initial.pls[j]?.map (·.life)).getD 0) = if j = contributor then 60 else 0 := by
    have member := List.mem_filter.mp hj
    have within : j < (setupTeams c g).pls.length := by
      simpa [hn, setupTeams_pls] using List.mem_range.mp member.1
    have sameTeam : teamOf initial j = teamOf initial player := by simpa using member.2
    simp only [teams] at sameTeam
    change (((PregameV.setLife c (setupTeams c g)).pls[j]?.map (·.life)).getD 0) = _
    rw [setLife_life c _ j within]
    by_cases active : player = arch <;> by_cases same : j = arch <;>
      simp_all [lifeEntry, life0, variant, mode, contributor, opponent]
  have sumUnique (xs : List Nat) (nodup : xs.Nodup) :
      (xs.map (fun j => if j = contributor then (60 : Int) else 0)).sum =
        if contributor ∈ xs then 60 else 0 := by
    induction xs with
    | nil => simp
    | cons head tail ih =>
      obtain ⟨absent, rest⟩ := List.nodup_cons.mp nodup
      by_cases same : head = contributor
      · subst head; simp [absent, ih rest]
      · simp [same, Ne.symm same, ih rest]
  have sharing : shared initial = true := by
    simp [initial, PregameV.setLife, setupTeams, variant, mode, shared, commanderArch]
  change lifeV initial player = 60
  simp only [lifeV, sharing, if_true, teamLife]
  have mapped := List.map_congr_left lives
  have unique : (mates initial player).Nodup := by
    unfold mates
    exact List.nodup_range.filter _
  rw [mapped, sumUnique (mates initial player) unique, if_pos contributes]

/-- 904.13c: a configured Commander Archenemy game with seated players
uses each player's individual poison count for effects and state-based actions. -/
theorem commander_archenemy_poison (c : Cfg) (g : Game) (arch player : Nat)
    (variant : c.v = .archenemy arch) (mode : c.commanderArchenemy = true)
    (seated : player < g.pls.length) :
    let initial := PregameV.setLife c (setupTeams c g)
    shared initial = true ∧ sharedPoison initial = false ∧
      poisonV initial player = (g.pls[player]?.map (·.poison)).getD 0 := by
  let initial := PregameV.setLife c (setupTeams c g)
  have sharing : shared initial = true := by
    simp [initial, PregameV.setLife, setupTeams, variant, mode, shared, commanderArch]
  let p := g.pls[player]
  have hp : g.pls[player]? = some p := List.getElem?_eq_getElem seated
  have entry : initial.pls[player]? = some
      { p with life := lifeEntry c (setupTeams c g) player, commanderDamageLoses := true, sharesPoison := false } := by
    have damageRule : (V.archenemy arch != .brawl2 && V.archenemy arch != .brawlM) = true := rfl
    simp [initial, PregameV.setLife, setupTeams, seated, variant, mode, commanderArch, p, damageRule]
  have unpooled : sharedPoison initial = false := by
    cases h : sharedPoison initial with
    | false => rfl
    | true =>
      have every : initial.pls.all (·.sharesPoison) = true := by simpa [sharedPoison, sharing] using h
      have impossible := List.all_eq_true.mp every _ (List.mem_of_getElem? entry)
      simp at impossible
  change shared initial = true ∧ sharedPoison initial = false ∧ poisonV initial player = _
  exact ⟨sharing, unpooled, by simp [poisonV, unpooled, hp, entry]⟩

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
    simp [shared, PregameV.setLife, commanderArch, hv, hs]
  let init := { PregameV.setLife c (pregameHands c n sh0 ml g) with apl := startOf c % n }
  have fields := setupOpening_fields c n init
  have life : teamLife (setupOpening c n init).g pl = teamLife init pl := by
    simp [teamLife, mates, teamOf, fields.1, fields.2.1]
  have mode : shared (setupOpening c n init).g = true := by
    simpa [shared, fields.2.1, fields.2.2] using sharing
  split
  · let before := (setupOpening c n init).g
    let seat := planarPrimary before.view (startOf c % n)
    let after := initialPlane seat before
    have players : after.pls = before.pls := (initialPlane_book seat before).2.2.1
    have teams : after.team = before.team := (initialPlane_book seat).team before
    have sharingMode : after.tshare = before.tshare := (initialPlane_book seat).tshare before
    have hLife : teamLife after pl = teamLife before pl := by
      simp [teamLife, mates, teamOf, players, teams]
    have sameMode : shared after = true := by
      simpa only [shared, teams, sharingMode] using mode
    exact ⟨sameMode, hLife.trans (life.trans base)⟩
  · exact ⟨mode, life.trans base⟩

/-- 103.4a and 810.4: a configured Two-Headed Giant team starts with 30 shared life. -/
theorem pregame_twoHG_team_life (c : Cfg) (n sh0 ml) (g : Game) (pl : Nat)
    (hv : c.v = .twoHG) (hs : (pregameHands c n sh0 ml g).team.isSome = true)
    (ht : (mates (pregameHands c n sh0 ml g) pl).length = 2) :
    shared (pregameVG c n sh0 ml g) = true ∧ teamLife (pregameVG c n sh0 ml g) pl = 30 := by
  simpa [ht] using pregame_giant_life c n sh0 ml g pl hv hs

/-- 810.2: the configured Two-Headed Giant game uses the engine's
shared team turn and priority rules. -/
theorem pregame_giant_team_turns (c : Cfg) (n sh0 ml) (g : Game)
    (hv : c.v = .twoHG) (hs : (pregameHands c n sh0 ml g).team.isSome = true) :
    teamTurns (pregameVG c n sh0 ml g) = true := by
  have sharing := (pregame_giant_life c n sh0 ml g (startOf c % n) hv hs).1
  simp [teamTurns, sharing]

/-- 103.8b: after Two-Headed Giant setup, regular step advancement
skips the opening team's draw step. -/
theorem pregame_giant_skips_draw (c : Cfg) (n sh0 ml) (s : FC) (attacked : Bool)
    (hv : c.v = .twoHG) (hu : s.pos.step = .upkeep)
    (hs : (pregameHands c n sh0 ml s.cc.c.ps.s.g).team.isSome = true) :
    let first := pregameV c n sh0 ml s
    advanceG n first.cc.c.ps.s.g attacked first.pos = { first.pos with step := .main1 } := by
  let first := pregameV c n sh0 ml s
  have sharing : shared first.cc.c.ps.s.g = true :=
    (pregame_giant_life c n sh0 ml s.cc.c.ps.s.g (startOf c % n) hv hs).1
  have pooled : sharedPoison first.cc.c.ps.s.g = true := by
    change sharedPoison (pregameVG c n sh0 ml s.cc.c.ps.s.g) = true
    change shared (pregameVG c n sh0 ml s.cc.c.ps.s.g) = true at sharing
    simp [sharedPoison, sharing, pregameVG_pls, PregameV.setLife, commanderArch, hv]
  have turn : first.pos.turn = 1 := rfl
  have step : first.pos.step = .upkeep := hu
  change advanceG n first.cc.c.ps.s.g attacked first.pos = { first.pos with step := .main1 }
  simp [advanceG, pooled, turn, step]

theorem life0_2hg (c : Cfg) (h : c.v = .twoHG) (i : Nat) : life0 c i = 30 := by simp [life0, h]
theorem life0_brawl2 (c : Cfg) (h : c.v = .brawl2) (i : Nat) : life0 c i = 25 := by simp [life0, h]
theorem life0_arch (c : Cfg) (a : Nat) (h : c.v = .archenemy a)
    (standard : c.commanderArchenemy = false) : life0 c a = 40 := by simp [life0, h, standard]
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
    (hv : c.v = .archenemy a) (standard : c.commanderArchenemy = false)
    (ha : a < (pregameVG c n sh0 ml g).pls.length) :
    ((pregameVG c n sh0 ml g).pls[a]?).map (·.life) = some 40 := by
  simpa [life0, hv, standard] using start_life c n sh0 ml g a (by simp [hv]) ha

theorem pregame_vanguard_life (c : Cfg) (n sh0 ml) (g : Game) (player : Nat)
    (variant : c.v = .vanguard) (seat : player < (pregameVG c n sh0 ml g).pls.length) :
    ((pregameVG c n sh0 ml g).pls[player]?).map (·.life) = some (20 + c.lmod player) := by
  simpa [life0, variant] using start_life c n sh0 ml g player (by simp [variant]) seat

/-- 103.5a: the Vanguard opening draw moves seven plus the hand modifier
from the library into the hand when the library has enough cards. -/
theorem vanguard_opening_draw (c : Cfg) (pl : Nat) (g : Game)
    (h : (7 + c.hmod pl).toNat ≤ Zones405.libSize g pl) :
    Zones405.handSz (drawN pl (handN c pl) g) pl =
      Zones405.handSz g pl + (7 + c.hmod pl).toNat :=
  (StartHand.drawK_counts pl (handN c pl) g h).2

/-- After returning the previous hand and shuffling, the Vanguard mulligan
redraw uses the same hand modifier as the opening draw. -/
theorem vanguard_mulligan_redraw (c : Cfg) (player : Nat) (order : List Nat) (g : Game) :
    let shuffled := shuffle player order (toLibAll player (handIds player g) g)
    Zones405.handSz shuffled player = 0 →
    handN c player ≤ Zones405.libSize shuffled player →
    Zones405.handSz (mullRedraw c player order g) player = (7 + c.hmod player).toNat := by
  dsimp only
  intro empty enough
  have count := (StartHand.drawK_counts player _ _ enough).2
  rw [empty, Nat.zero_add] at count
  exact count

theorem vanguard_first_multiplayer_mulligan (c : Cfg) (variant : c.v = .vanguard)
    (multiplayer : c.multi = true) : bottomN c 1 = 0 := by
  simp [bottomN, freeMull, variant, multiplayer]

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

/-- The configured commander step produces a designated face-up command-zone object. -/
theorem setupCommander_face_up (g : Game) (o : GO) (ho : o ∈ g.objs) (hz : o.zone = .library) :
    ∃ x ∈ (setupCommander g o.p.id).objs, x.p.id = g.fresh ∧ x.zone = .command ∧
      downNow (setupCommander g o.p.id) x.p.id = false ∧ x.cmdr.isSome = true := by
  obtain ⟨r, hr, x, hx, hi, hb⟩ :=
    GameMain.firstTo_hit (fun y => y.p.id == o.p.id && y.zone == .library) .command g.fresh g.objs
      ⟨o, ho, by simp [hz]⟩
  refine ⟨{ x with cmdr := some (x.cmdr.getD o.p.id) }, ?_, hi, hb, ?_, rfl⟩
  · simpa [setupCommander, moveFirst, hr, hi, hb] using
      (List.mem_map_of_mem (f := fun y =>
        if y.p.id == g.fresh && y.zone == .command then
          { y with cmdr := some (y.cmdr.getD o.p.id) }
        else y) hx)
  · simp [downNow, setupCommander, moveFirst, hr, hi, List.any_filter]

/-- 103.2e, 315.6, 905.5, 109.4g, 613.7j: the command-zone setup
puts each eligible selection under its owner's control at timestamp zero. -/
theorem consp_cmd (c : Cfg) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (hc : startsInCommand c o = true) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧
      x.p.ctrl = x.owner ∧ x.owner = o.owner ∧ x.p.ts = 0 := by
  let x : GO := { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } }
  exact ⟨x, List.mem_map.mpr ⟨o, ho, by simp [hc, x]⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem conspiracy_owner_controls (c : Cfg) (g : Game) (o : GO)
    (ho : o ∈ g.objs) (eligible : conspiracyFromSideboard c o = true)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧
      x.owner = o.owner ∧ x.p.ctrl = o.owner := by
  obtain ⟨x, hx, hid, zone, ctrl, owner, _⟩ :=
    consp_cmd c g o ho (by simp [startsInCommand, notDungeon, eligible])
  exact ⟨x, hx, hid, zone, owner, ctrl.trans owner⟩

theorem vanguard_owner_controls (c : Cfg) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (hv : o.p.id ∈ c.vang)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧ x.p.ctrl = o.owner := by
  obtain ⟨x, hx, hid, hz, hc, hown, _⟩ := consp_cmd c g o ho (by simp [startsInCommand, notDungeon, hv])
  exact ⟨x, hx, hid, hz, hc.trans hown⟩

theorem supplementary_command (c : Cfg) (g : Game) (o : GO)
    (ho : o ∈ g.objs) (hs : supplementaryInCommand c o = true)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧
      x.owner = o.owner ∧ x.p.ctrl = o.owner ∧ x.p.nontrad = true := by
  let x : GO := { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } }
  have eligible : startsInCommand c o = true := by simp [startsInCommand, notDungeon, hs]
  refine ⟨x, List.mem_map.mpr ⟨o, ho, by simp [eligible, x]⟩, rfl, rfl, rfl, rfl, ?_⟩
  simp only [supplementaryInCommand, Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨hp | hp, _⟩ | ⟨hp, _⟩ <;> simp [x, SB.Perm.nontrad, hp]

/-- 718.2: the designated Attraction begins in command under its owner's control. -/
theorem attraction_command (c : Cfg) (g : Game) (o : GO)
    (present : o ∈ g.objs) (selected : attractionInCommand c o = true)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧ x.p.ctrl = o.owner := by
  obtain ⟨x, mem, id, zone, controller, owner, _⟩ :=
    consp_cmd c g o present (by simp [startsInCommand, notDungeon, selected])
  exact ⟨x, mem, id, zone, controller.trans owner⟩

theorem vanguard_beginning_timestamp (c : Cfg) (g : Game) (o : GO)
    (present : o ∈ g.objs) (selected : o.p.id ∈ c.vang)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧ x.p.ts = 0 := by
  obtain ⟨x, mem, id, zone, _, _, stamp⟩ :=
    consp_cmd c g o present (by simp [startsInCommand, notDungeon, selected])
  exact ⟨x, mem, id, zone, stamp⟩

theorem conspiracy_beginning_timestamp (c : Cfg) (g : Game) (o : GO)
    (present : o ∈ g.objs) (eligible : conspiracyFromSideboard c o = true)
    (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    ∃ x ∈ (commandSetup c g).objs, x.p.id = o.p.id ∧ x.zone = .command ∧ x.p.ts = 0 := by
  obtain ⟨x, mem, id, zone, _, _, stamp⟩ :=
    consp_cmd c g o present (by simp [startsInCommand, notDungeon, eligible])
  exact ⟨x, mem, id, zone, stamp⟩

theorem command_control_stable (g : Game) (o : GO) (present : o ∈ g.objs)
    (zone : o.zone = .command) : o ∈ (setCtl g).objs := by
  exact List.mem_map.mpr ⟨o, present, by simp [ctlO, zone]⟩

/-- 905.4a: an eligible hidden-agenda selection starts face down and its
owner can look at it. Both records refer to a card actually in setup. -/
theorem hidden_conspiracy (c : Cfg) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (hc : conspiracyFromSideboard c o = true) (hh : (o.p.id, true) ∈ c.consp) :
    fdRow o.p.id ∈ (commandSetup c g).down ∧
      (o.owner, o.p.id) ∈ (commandSetup c g).dlook := by
  have eligible : c.consp.any (fun pick => pick.1 == o.p.id && pick.2) = true :=
    List.any_eq_true.mpr ⟨(o.p.id, true), hh, by simp⟩
  have hmem : o ∈ g.objs.filter (fun x =>
      conspiracyFromSideboard c x && c.consp.any (fun pick => pick.1 == x.p.id && pick.2)) :=
    List.mem_filter.mpr ⟨ho, by simp [hc, eligible]⟩
  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨o, hmem, rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨o, hmem, rfl⟩)⟩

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

theorem vanguard_configured_limit (rules : Rules) (c : Cfg) (g : Game) (player : Nat)
    (variant : c.v = .vanguard) :
    overMax (configureVanguard rules c) g player = decide (handN c player < handSize g player) := by
  exact van_over (configureVanguard rules c) c.hmod (by simp [configureVanguard, variant]) g player

end CR.CovW4_K36
