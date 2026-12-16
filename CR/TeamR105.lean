import CR.TeamR104
set_option linter.deprecated false
set_option linter.unusedVariables false
/-!
# R105 (GAPS 373): harvest of the team machine (R104 hub fields `Game.team`, `Game.tshare`)

Leaf module, no hub edit. Whole-team statements on the machine's SBA round `Gm.step` and stop test
`gameOver`: 704.6a/704.6b (the TEAM loses: every member, already out or not), 704.5c/104.3d outside
Two-Headed Giant, 104.4d (all remaining teams lose at once: nobody is left, a draw), 104.2c (a team
whose rivals have all left wins, even with members out), 806.1/808.5 (no shared life: a loss is
individual).
-/
namespace CR.TeamR105
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.TeamR104

/-- In shared-team combat, live teammates can act for the attacking
side and live opposing seats are defending players. -/
theorem shared_combat_player_roles (g : Game) (prot : Nat → Option Nat) (active player : Nat)
    (sharedTurns : teamTurns g = true) (live : liveP g player = true)
    (seated : player < g.pls.length) :
    (seatAllowed g active player = true ↔ teamOf g active = teamOf g player) ∧
    (atkTgtOK g prot g.pls.length active (.pl player) = true ↔
      teamOf g active ≠ teamOf g player) := by
  refine ⟨seatAllowed_shared_iff g active player sharedTurns live, ?_⟩
  simp [atkTgtOK, defOf, opposingTeam, live, seated]

/-- 102.2: in a two-seat game without teams, the other seat is the opponent. -/
theorem opponent_two_players (g : Game) (player other : Nat)
    (hsolo : g.team = none) (hn : g.pls.length = 2)
    (hp : player < g.pls.length) (ho : other < g.pls.length) :
    opposingTeam g player other = true ↔ other = 1 - player := by
  simp only [opposingTeam_without_teams g player other hsolo, bne_iff_ne, ne_eq]
  omega

/-- 102.3: teammate membership excludes the player, and opponents belong
to other teams. -/
theorem teammate_or_opponent (g : Game) (player other : Nat) (ho : other < g.pls.length) :
    (other ∈ (mates g player).filter (· != player) ↔
      other ≠ player ∧ teamOf g other = teamOf g player) ∧
    (opposingTeam g player other = true ↔ teamOf g other ≠ teamOf g player) := by
  simp only [mates, opposingTeam, List.mem_filter, List.mem_range, beq_iff_eq, bne_iff_ne, ho, true_and]
  exact ⟨and_comm, ⟨Ne.symm, Ne.symm⟩⟩

theorem yourTeam_includes_player (g : Game) (player : Nat) (hp : player < g.pls.length) :
    player ∈ mates g player := by
  simp [mates, hp]

/-- 102.4: a team-scoped effect includes the player, and in a game without
teams that player is its only possible seat. -/
theorem yourTeam_without_teams (g : Game) (player other : Nat)
    (hsolo : g.team = none) (hp : player < g.pls.length) :
    other ∈ mates g player ↔ other = player := by
  simp only [mates, List.mem_filter, List.mem_range, teamOf, hsolo, beq_iff_eq]
  constructor
  · exact And.right
  · intro h; exact ⟨h.symm ▸ hp, h⟩

/-! ## teammates read the same team totals -/

theorem mates_same (g : Game) {j k : Nat} (h : teamOf g j = teamOf g k) : mates g j = mates g k := by
  simp [mates, h]

theorem life_same (g : Game) {j k : Nat} (h : teamOf g j = teamOf g k) : teamLife g j = teamLife g k := by
  simp [teamLife, mates_same g h]

theorem poison_same (g : Game) {j k : Nat} (h : teamOf g j = teamOf g k) : teamPoison g j = teamPoison g k := by
  simp [teamPoison, mates_same g h]

theorem cap_same (g : Game) {j k : Nat} (h : teamOf g j = teamOf g k) : poisonCap g j = poisonCap g k := by
  simp [poisonCap, mates_same g h]

/-- a player out of the game stays out through an SBA round (shared-team game) -/
theorem lost_stays (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (hl : p.lost = true) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  by_cases ha : applies g = true
  · rw [step_get g k p hs hk ha]; split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨p, rfl, hl⟩
  · simp only [step, ha]; exact ⟨p, hk, hl⟩

/-- THEOREM (704.6a): in a Two-Headed Giant game, a team with 0 or less life loses the game: after the
machine's SBA round every member of the team is out -/
theorem team_life_all (g : Game) (k j : Nat) (p : SB.Pl) (hs : shared g = true) (hj : g.pls[j]? = some p)
    (ht : teamOf g j = teamOf g k) (hL : teamLife g k ≤ 0) : ∃ q, (step g).pls[j]? = some q ∧ q.lost = true := by
  cases hp : p.lost
  · exact team_life_loses g j p hs hj hp (by rw [life_same g ht]; exact hL)
  · exact lost_stays g j p hs hj hp

/-- THEOREM (704.6b): in a Two-Headed Giant game (teams of two), a team with fifteen or more poison
counters loses the game: after the SBA round every member is out -/
theorem team_poison_all (g : Game) (k j : Nat) (p : SB.Pl) (hs : sharedPoison g = true) (hj : g.pls[j]? = some p)
    (ht : teamOf g j = teamOf g k) (h2 : (mates g k).length = 2) (hP : 15 ≤ teamPoison g k) :
    ∃ q, (step g).pls[j]? = some q ∧ q.lost = true := by
  cases hp : p.lost
  · refine team_poison_loses g j p hs hj hp ?_
    rw [cap_same g ht, poison_same g ht, cap_two g k h2]; exact hP
  · exact lost_stays g j p (shared_of_sharedPoison g hs) hj hp

/-! ## no shared life: individual losses -/

theorem plain_get (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = false) (he : empG g = false) (hk : g.pls[k]? = some p) :
    (step g).pls[k]? = some (if SB.loses p then { p with lost := true } else p) := by
  by_cases ha : applies g = true
  · simp only [step, ha, if_true, markPls, hs, he]; simp [hk]
  · have hl : SB.loses p = false := by
      cases e : SB.loses p
      · rfl
      · exfalso; apply ha
        have : (plView g).any SB.loses = true := by
          rw [plain_view g hs he]; exact List.any_eq_true.mpr ⟨p, List.mem_of_getElem? hk, e⟩
        simp [applies, SB.applies, bfView, bfViewB, this]
    simp only [step, ha, hl]; simp [hk]

/-- THEOREM (704.5c/104.3d): outside Two-Headed Giant a player with ten or more poison counters loses
the game in the machine's SBA round -/
theorem poison_ten_loses (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = false) (he : empG g = false) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hP : 10 ≤ p.poison) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  rw [plain_get g k p hs he hk]
  have : SB.loses p = true := by simp [SB.loses, hin, hP]
  rw [if_pos this]; exact ⟨_, rfl, rfl⟩

/-- THEOREM (806.1: Free-for-All, players compete as individuals): without teams a player leaves only
for their own loss condition; another player's loss changes nothing for them -/
theorem ffa_individual (g : Game) (k : Nat) (p : SB.Pl) (hn : g.team = none) (hk : g.pls[k]? = some p)
    (hl : SB.loses p = false) : (step g).pls[k]? = some p := by
  rw [plain_get g k p (none_plain g hn) (by simp [empG, hn]) hk, if_neg (by simp [hl])]

/-- THEOREM (808.5: Team vs. Team does not share resources, life included): with teams but no shared
life, a player whose own record does not lose stays in, whatever happens to teammates -/
theorem tvt_individual (g : Game) (k : Nat) (p : SB.Pl) (T : Nat → Nat) (ht : g.team = some T)
    (hsh : g.tshare = false) (he : g.emp = none) (hk : g.pls[k]? = some p) (hl : SB.loses p = false) : (step g).pls[k]? = some p := by
  rw [plain_get g k p (by simp [shared, hsh]) (by simp [empG, he]) hk, if_neg (by simp [hl])]

/-- THEOREM (808.5 converse side): with teams but no shared life, a player at 0 or less life loses
on their own -/
theorem tvt_life_loses (g : Game) (k : Nat) (p : SB.Pl) (T : Nat → Nat) (ht : g.team = some T)
    (hsh : g.tshare = false) (he : g.emp = none) (hk : g.pls[k]? = some p) (hin : p.lost = false) (hL : p.life ≤ 0) :
    ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  rw [plain_get g k p (by simp [shared, hsh]) (by simp [empG, he]) hk]
  have : SB.loses p = true := by simp [SB.loses, hin, hL]
  rw [if_pos this]; exact ⟨_, rfl, rfl⟩

/-! ## 104.4d: all remaining teams lose at once -/

/-- THEOREM (104.4d): in a Two-Headed Giant game where every player still in the game loses in the
same SBA round, after that round nobody is left in the game: a draw -/
theorem all_teams_lose (g : Game) (hs : shared g = true)
    (hall : ∀ k p, g.pls[k]? = some p → p.lost = false → SB.loses (tv g k p) = true) (n : Nat) :
    alive n (step g) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k _
  simp only [inGame, Option.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro q hq
  obtain ⟨p, hp⟩ : ∃ p, g.pls[k]? = some p := by
    cases hp : g.pls[k]? with
    | some p => exact ⟨p, rfl⟩
    | none =>
      exfalso
      have : (step g).pls[k]? = none := by
        by_cases ha : applies g = true
        · simp only [step, ha, if_true, markPls, hs]; rw [tmk_get]; simp [hp]
        · simp [step, ha, hp]
      rw [this] at hq; cases hq
  have : ∃ q', (step g).pls[k]? = some q' ∧ q'.lost = true := by
    cases e : p.lost
    · have h1 := hall k p hp e
      rw [step_get g k p hs hp (applies_of g k p hs hp h1), if_pos h1]; exact ⟨_, rfl, rfl⟩
    · exact lost_stays g k p hs hp e
  obtain ⟨q', h1, h2⟩ := this
  rw [hq] at h1; cases h1; simp [h2]

/-- the same with every team at 0 or less life -/
theorem all_teams_dead (g : Game) (hs : shared g = true) (hL : ∀ k, k < g.pls.length → teamLife g k ≤ 0) (n : Nat) :
    alive n (step g) = [] :=
  all_teams_lose g hs (fun k p hp hin => by
    have hk : k < g.pls.length := (List.getElem?_eq_some_iff.mp hp).1
    rw [tv_loses]; simp [hin, hL k hk]) n

/-! ## 104.2c: a team whose rivals have all left wins -/

/-- THEOREM (104.2c): in a team game, once every player of every other team has left, the game is
over and q's team wins, whichever of its own members are already out -/
theorem rivals_left (n : Nat) (s : FC) (T : Nat → Nat) (hn : 2 ≤ n) (ht : s.cc.c.ps.s.g.team = some T)
    (q : Nat) (hq : q ∈ alive n s.cc.c.ps.s.g) (hleft : ∀ p, T p ≠ T q → p ∉ alive n s.cc.c.ps.s.g) :
    gameOver n s = true ∧ ∀ p ∈ alive n s.cc.c.ps.s.g, T p = T q := by
  have hall : ∀ p ∈ alive n s.cc.c.ps.s.g, T p = T q := fun p hp => by
    exact Decidable.byContradiction (fun hne => hleft p hne hp)
  refine ⟨?_, hall⟩
  match hal : alive n s.cc.c.ps.s.g with
  | [] => rw [hal] at hq; simp at hq
  | a :: r =>
    have ha : T a = T q := hall a (by rw [hal]; simp)
    exact team_over_flag n s T hn ht a r hal (fun p hp => by rw [hall p (by rw [hal]; simp [hp]), ha])

/-! ## witnesses: the hypotheses hold in concrete games -/

/-- both Two-Headed Giant teams below 1 life (704.6a for both teams, 104.4d) -/
def w3 : Game where
  objs := []
  pls := [⟨-1, 0, false, false, [], [], false, [], true, true⟩, ⟨0, 0, false, false, [], [], false, [], true, true⟩,
          ⟨2, 0, false, false, [], [], false, [], true, true⟩, ⟨-4, 0, false, false, [], [], false, [], true, true⟩]
  team := some (fun k => k / 2)
  tshare := true

theorem w3_sat : shared w3 = true ∧ ∀ k, k < w3.pls.length → teamLife w3 k ≤ 0 := by
  refine ⟨rfl, ?_⟩; intro k hk
  have : k < 4 := hk
  exact (by decide : ∀ k, k < 4 → teamLife w3 k ≤ 0) k this


end CR.TeamR105

/-! ## 802: attack multiple players (R102 gate, option `adjOnly` off) -/
namespace CR.TeamR105
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.MultiR102

section atk
variable (M : MP) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC)

/-- THEOREM (802.1/802.3): with the attack multiple players option (no seat or range limit), the
active player may send each attacking creature at a different opponent in ONE declaration (or all at
one): the gate passes the declaration to the real loop unchanged -/
theorem multi_attack_ok (as : List (Nat × ATgt)) (hM : M.adjOnly = false) (hr : ∀ p, M.rng p = none)
    (hall : ∀ x ∈ as, ∃ q, x.2 = .pl q ∧ q < R.table.n ∧ liveP (gOf s) q = true ∧ M.team (declaringController (gOf s) s.pos.active x.1) ≠ M.team q) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = lstep R ctr cpy dest tgt legal X a s (.attack as) := by
  apply accepted_eq
  simp only [mgate, List.all_eq_true]
  intro x hx
  obtain ⟨q, e, hq, hl, ht⟩ := hall x hx
  have hne : declaringController (gOf s) s.pos.active x.1 ≠ q := fun h => ht (by rw [h])
  simp [attackIn, atkIn, e, defOf, defOK, inR, hr, hM, hq, hl, ht, hne]

/-- THEOREM (802.2): every opponent of the active player still in the game is a defending player:
an attack on any one of them is passed to the loop -/
theorem opp_defending (c q : Nat) (hM : M.adjOnly = false) (hr : ∀ p, M.rng p = none)
    (hq : q < R.table.n) (hl : liveP (gOf s) q = true) (ht : M.team (declaringController (gOf s) s.pos.active c) ≠ M.team q) :
    mstep M R ctr cpy dest tgt legal X a s (.attack [(c, .pl q)]) = lstep R ctr cpy dest tgt legal X a s (.attack [(c, .pl q)]) :=
  multi_attack_ok M R ctr cpy dest tgt legal X a s _ hM hr (fun x hx => by
    simp at hx; subst hx; exact ⟨q, rfl, hq, hl, ht⟩)

end atk

/-! ## 803: attack left / attack right (a gate in the R102 style) -/

/-- OWN CALL (HOLES-FILLED R105): seats are numbered in turn order and turn order passes to the left
(101.4, 808.4), so "to the left" is the next live seat in turn order, wrapping around -/
abbrev lseq := liveSeatsToLeft

/-- 803.1a: a's nearest opponent to the left (teammates and players who left are skipped) -/
def nearL (M : MP) (n : Nat) (g : Game) (a : Nat) : Option Nat := (lseq n g a).find? (fun q => M.team q != M.team a)
/-- 803.1b: a's nearest opponent to the right -/
def nearR (M : MP) (n : Nat) (g : Game) (a : Nat) : Option Nat := (lseq n g a).reverse.find? (fun q => M.team q != M.team a)

def near (left : Bool) (M : MP) (n : Nat) (g : Game) (a : Nat) : Option Nat := if left then nearL M n g a else nearR M n g a

/-- 803.1a/b: every attacked player (or controller / protector) is the one nearest opponent on that side -/
def sideOK (left : Bool) (M : MP) (n : Nat) (s : FC) : FIn → Bool
  | .attack as => as.all (fun x => match x.2 with
      | .pl q => near left M n (gOf s) s.pos.active == some q
      | .pw i => near left M n (gOf s) s.pos.active == ctrlOf (gOf s) i
      | .battle i => near left M n (gOf s) s.pos.active == s.cc.prot i)
  | _ => true

section side
variable (left : Bool) (M : MP) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def sstep (s : FC) (i : FIn) : FC :=
  if sideOK left M R.table.n s i && mgate M R.table.n s i then lstep R ctr cpy dest tgt legal X a s i else s

/-- THEOREM (803.1a): with the attack left option, an attack on any player but the nearest opponent to
the attacker's left is refused: the game does not move -/
theorem left_only (s : FC) {as : List (Nat × ATgt)} {c q : Nat} (hm : (c, .pl q) ∈ as)
    (h : nearL M R.table.n (gOf s) s.pos.active ≠ some q) :
    sstep true M R ctr cpy dest tgt legal X a s (.attack as) = s := by
  have : sideOK true M R.table.n s (.attack as) = false := by
    simp only [sideOK]; exact all_false hm (by simp [near, h])
  simp [sstep, this]

/-- THEOREM (803.1b): with the attack right option, likewise for the nearest opponent to the right -/
theorem right_only (s : FC) {as : List (Nat × ATgt)} {c q : Nat} (hm : (c, .pl q) ∈ as)
    (h : nearR M R.table.n (gOf s) s.pos.active ≠ some q) :
    sstep false M R ctr cpy dest tgt legal X a s (.attack as) = s := by
  have : sideOK false M R.table.n s (.attack as) = false := by
    simp only [sideOK]; exact all_false hm (by simp [near, h])
  simp [sstep, this]
end side

theorem lseq_mem {n : Nat} {g : Game} {a q : Nat} (h : q ∈ lseq n g a) : q < n ∧ liveP g q = true ∧ q ≠ a := by
  simp only [lseq, liveSeatsToLeft, ring, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨h1, h2, by omega⟩

/-- THEOREM (803.1, 803.1a/b "nearest opponent"): the player an attack must go to under the attack
left/right option is an opponent (other team) still in the game, never a teammate or a player who left -/
theorem near_opp (left : Bool) (M : MP) (n : Nat) (g : Game) (a q : Nat) (h : near left M n g a = some q) :
    q < n ∧ liveP g q = true ∧ M.team q ≠ M.team a := by
  cases left
  · simp only [near, nearR, Bool.false_eq_true, if_false] at h
    have hm := List.mem_of_find?_eq_some h
    have ht := List.find?_some h
    obtain ⟨h1, h2, _⟩ := lseq_mem (List.mem_reverse.mp hm)
    exact ⟨h1, h2, by simpa using ht⟩
  · simp only [near, nearL, if_true] at h
    have hm := List.mem_of_find?_eq_some h
    have ht := List.find?_some h
    obtain ⟨h1, h2, _⟩ := lseq_mem hm
    exact ⟨h1, h2, by simpa using ht⟩


/-- 808.2 / 808.4: each team supplies a contiguous block of seats.
Seats are ordered to the left, so integer division selects the central
seat or the one immediately left of the midpoint. -/
def teamVsTeamStart (sizes : List Nat) (startingTeam : Nat) : Option Nat :=
  sizes[startingTeam]?.map fun size => (sizes.take startingTeam).sum + size / 2

def setupTeamVsTeam (g : Game) (sizes : List Nat) (startingTeam : Nat) : Option (Game × MP × Nat) := do
  if !(decide (2 ≤ sizes.length ∧ sizes.sum = g.pls.length) &&
      sizes.all (fun size => size != 0)) then none else
    let seats := (sizes.zipIdx).flatMap (fun (size, team) => List.replicate size team)
    let team := fun seat => seats[seat]?.getD seat
    let first ← teamVsTeamStart sizes startingTeam
    some ({ g with team := some team, tshare := false, emp := none }, { team := team }, first)

theorem team_vs_team_start_middle (sizes : List Nat) (startingTeam size : Nat)
    (selected : sizes[startingTeam]? = some size) :
    teamVsTeamStart sizes startingTeam = some ((sizes.take startingTeam).sum + size / 2) := by
  simp [teamVsTeamStart, selected]

example : teamVsTeamStart [3, 4, 5] 1 = some 5 := by decide
example : teamVsTeamStart [3, 4, 5] 2 = some 9 := by decide

/-- 811.1–3: seats are occupied in repeating team order. A setup
supplies the roster size and the players already seated in that order. -/
def alternatingTeam (teams seat : Nat) : Nat := seat % teams

def setupAlternatingTeams (g : Game) (teams members : Nat) : Option (Game × MP) :=
  if 2 ≤ teams ∧ 0 < members ∧ g.pls.length = teams * members then
    let assignment := alternatingTeam teams
    let options : MP := { rng := fun _ => some 2, team := assignment, adjOnly := true }
    some ({ g with team := some assignment, tshare := false, emp := none }, options)
  else none

theorem alternating_setup_valid (g configured : Game) (teams members : Nat) (options : MP)
    (setup : setupAlternatingTeams g teams members = some (configured, options)) :
    2 ≤ teams ∧ 0 < members ∧ configured.pls.length = teams * members := by
  unfold setupAlternatingTeams at setup
  split at setup
  · rename_i valid
    cases setup
    exact valid
  · contradiction

theorem alternating_setup_team (g configured : Game) (teams members seat : Nat) (options : MP)
    (setup : setupAlternatingTeams g teams members = some (configured, options)) :
    teamOf configured seat = alternatingTeam teams seat ∧
      options.team seat = teamOf configured seat ∧ options.adjOnly = true := by
  unfold setupAlternatingTeams at setup
  split at setup
  · cases setup
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem alternating_the_same_team_at_stride (teams seat : Nat) :
    alternatingTeam teams (seat + teams) = alternatingTeam teams seat := by
  simp [alternatingTeam, Nat.add_mod]

theorem alternating_neighbors_oppose (teams seat : Nat) (enough : 2 ≤ teams) :
    alternatingTeam teams (seat + 1) ≠ alternatingTeam teams seat := by
  have rem := Nat.mod_lt seat (by omega : 0 < teams)
  unfold alternatingTeam
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < teams)]
  by_cases wraps : seat % teams + 1 < teams
  · rw [Nat.mod_eq_of_lt wraps]
    omega
  · have atBoundary : seat % teams + 1 = teams := by omega
    rw [atBoundary, Nat.mod_self]
    omega

theorem alternating_last_and_first_oppose (teams members : Nat)
    (enough : 2 ≤ teams) (nonempty : 0 < members) :
    alternatingTeam teams (teams * members - 1) ≠ alternatingTeam teams 0 := by
  have positive := Nat.mul_pos (by omega : 0 < teams) nonempty
  have h := alternating_neighbors_oppose teams (teams * members - 1) enough
  rw [Nat.sub_add_cancel (by omega : 1 ≤ teams * members)] at h
  simpa [alternatingTeam] using h.symm

/-- THEOREM (811.4): with the Alternating Teams seat rule, a planeswalker whose controller is not seated
next to the attacker, or a battle whose protector is not, can't be attacked: the game does not move -/
theorem alt_adj_obj (M : MP) (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) {as : List (Nat × ATgt)} {c : Nat}
    (t : ATgt) (hm : (c, t) ∈ as) (hM : M.adjOnly = true) (q : Nat)
    (hq : defOf (gOf s) s.cc.prot t = some q)
    (h : dist (ring R.table.n (gOf s)) (declaringController (gOf s) s.pos.active c) q ≠ 1) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s := by
  apply refused M R ctr cpy dest tgt legal X a
  exact all_false hm (by simp [attackIn, atkIn, hq, defOK, hM, h])

/-- THEOREM (800.4: multiplayer games continue after players leave): without teams, while two
players are still in the game it goes on -/
theorem goes_on (n : Nat) (s : FC) (hn : s.cc.c.ps.s.g.team = none)
    (noneDraw : EffWinLose.globalDraw s.cc.c.ps.s.g = false) (p q : Nat)
    (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) (hpq : p ≠ q) : gameOver n s = false := by
  cases h : gameOver n s
  · rfl
  · exact absurd (one_winner n s h noneDraw hn p q hp hq) hpq

end CR.TeamR105
