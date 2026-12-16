import CR.TeamR103
/-!
# R104 (GAPS 373): team rules ON THE MACHINE (hub fields `Game.team`, `Game.tshare`)

The hub now carries the team variant: `Game.team : Option (Nat → Nat)` (none = no teams) and
`Game.tshare` (810.4/810.10 shared life and poison). `Gm.step`'s loss check reads `Gm.plView`:
the real player records, or in a shared-team game a team view in which 704.5a/c look at the
TEAM's life total and poison counters and a lost teammate counts as a loss (810.8a,c,d). The
loop's `gameOver` stops once every player still in the game is on one team (104.2a/104.3g/810.8).
This module proves those rules about the machine's own `Gm.step`, `gameOver` and `grun`.
-/
namespace CR.TeamR104
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem tmk_get (g : Game) : ∀ (i j : Nat) (ps : List SB.Pl),
    (tmk g i ps)[j]? = (ps[j]?).map (fun p => if SB.loses (tv g (i+j) p) then { p with lost := true } else p)
  | _, _, [] => by simp [tmk]
  | i, 0, p :: ps => by simp [tmk]
  | i, j+1, p :: ps => by
    simp only [tmk, List.getElem?_cons_succ]; rw [tmk_get g (i+1) j ps]; simp [Nat.add_assoc, Nat.add_comm 1 j]

theorem tvl_get (g : Game) : ∀ (i j : Nat) (ps : List SB.Pl), (tvl g i ps)[j]? = (ps[j]?).map (tv g (i+j))
  | _, _, [] => by simp [tvl]
  | i, 0, p :: ps => by simp [tvl]
  | i, j+1, p :: ps => by
    simp only [tvl, List.getElem?_cons_succ]; rw [tvl_get g (i+1) j ps]; simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- the loss test the machine applies to seat k with record p in a shared-team game -/
theorem tv_loses (g : Game) (k : Nat) (p : SB.Pl) : SB.loses (tv g k p) =
    (!p.lost && (decide (teamLife g k ≤ 0) || p.drewEmpty || mateLost g k || (if sharedPoison g then decide (poisonCap g k ≤ teamPoison g k) else decide (10 ≤ p.poison)) || (p.commanderDamageLoses && p.cdm.any (fun e => decide (21 ≤ e.2))))) := by
  simp only [SB.loses, tv]
  by_cases pool : sharedPoison g = true <;> by_cases life : teamLife g k ≤ 0 <;>
    by_cases poison : poisonCap g k ≤ teamPoison g k <;>
    simp [pool, life, poison] <;> cases p.drewEmpty <;> cases mateLost g k <;> simp

/-- the SBA round runs whenever a seat's team view loses -/
theorem applies_of (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (hl : SB.loses (tv g k p) = true) : applies g = true := by
  have : (plView g).any SB.loses = true := by
    apply List.any_eq_true.mpr; refine ⟨tv g k p, ?_, hl⟩
    simp only [plView, hs, if_true]
    have e : (tvl g 0 g.pls)[k]? = some (tv g k p) := by rw [tvl_get]; simp [hk]
    exact List.mem_of_getElem? e
  simp [applies, SB.applies, bfView, bfViewB, this]

/-- the record seat k has after an SBA round of a shared-team game -/
theorem step_get (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (ha : applies g = true) :
    (step g).pls[k]? = some (if SB.loses (tv g k p) then { p with lost := true } else p) := by
  simp only [step, ha, if_true, markPls, hs]; rw [tmk_get]; simp [hk]

/-- THEOREM (810.8c, replaces 704.5a in Two-Headed Giant): a player whose team's life total is 0
or less loses the game in the machine's SBA round -/
theorem team_life_loses (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hL : teamLife g k ≤ 0) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hl : SB.loses (tv g k p) = true := by rw [tv_loses]; simp [hin, hL]
  rw [step_get g k p hs hk (applies_of g k p hs hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

theorem shared_of_sharedPoison (g : Game) (h : sharedPoison g = true) : shared g = true := by
  simp [sharedPoison] at h
  exact h.1

/-- THEOREM (810.8d/810.11, replaces 704.5c): a player whose team has the team's poison limit
(15 for two players, +5 per extra member) loses in the machine's SBA round -/
theorem team_poison_loses (g : Game) (k : Nat) (p : SB.Pl) (hs : sharedPoison g = true) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hP : poisonCap g k ≤ teamPoison g k) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have life : shared g = true := (shared_of_sharedPoison g hs)
  have hl : SB.loses (tv g k p) = true := by rw [tv_loses]; simp [hin, hs, hP]
  rw [step_get g k p life hk (applies_of g k p life hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

/-- 904.13c: with shared life and individual poison, the SBA reads the
player's own ten-counter limit. -/
theorem individual_poison_loses (g : Game) (k : Nat) (p : SB.Pl)
    (life : shared g = true) (individual : sharedPoison g = false)
    (hk : g.pls[k]? = some p) (live : p.lost = false) (poison : 10 ≤ p.poison) :
    ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have h : SB.loses (tv g k p) = true := by
    rw [tv_loses]; simp [individual, live, poison]
  rw [step_get g k p life hk (applies_of g k p life hk h), if_pos h]
  exact ⟨_, rfl, rfl⟩

/-- THEOREM (810.8a/810.8b): if a player on a team has lost (or conceded and left), every teammate
still in the game loses in the machine's next SBA round: the team loses as a whole -/
theorem mate_lost_loses (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hM : mateLost g k = true) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hl : SB.loses (tv g k p) = true := by rw [tv_loses]; simp [hin, hM]
  rw [step_get g k p hs hk (applies_of g k p hs hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

/-- THEOREM (810.8a with 704.5b): a player who drew from an empty library loses (and with them the team) -/
theorem team_drew_loses (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = true) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hD : p.drewEmpty = true) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hl : SB.loses (tv g k p) = true := by rw [tv_loses]; simp [hin, hD]
  rw [step_get g k p hs hk (applies_of g k p hs hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

/-- THEOREM (810.8c/d, 810.9, 810.10: no individual 704.5a/c in Two-Headed Giant): a player whose OWN
life is 0 or less, or who has 10+ poison counters, stays in the game while the team's total life is
positive, the team is under its poison limit, nobody on the team has lost and the player did not
draw from an empty library -/
theorem no_individual_loss (g : Game) (k : Nat) (p : SB.Pl) (hs : sharedPoison g = true) (hk : g.pls[k]? = some p)
    (hin : p.lost = false) (hL : 0 < teamLife g k) (hP : teamPoison g k < poisonCap g k)
    (hM : mateLost g k = false) (hD : p.drewEmpty = false) (hC : p.cdm = []) : ∃ q, (step g).pls[k]? = some q ∧ q.lost = false := by
  have hl : SB.loses (tv g k p) = false := by
    rw [tv_loses]; simp [hs, hin, hM, hD, hC]; omega
  by_cases ha : applies g = true
  · rw [step_get g k p (shared_of_sharedPoison g hs) hk ha, if_neg (by simp [hl])]; exact ⟨p, rfl, hin⟩
  · simp only [step, ha]; exact ⟨p, hk, hin⟩

/-- THEOREM (810.8d): a team of two players loses at fifteen poison counters -/
theorem cap_two (g : Game) (k : Nat) (h : (mates g k).length = 2) : poisonCap g k = 15 := by
  simp [poisonCap, h]

/-- THEOREM (810.11): each player a team has beyond the second adds five to its poison limit -/
theorem cap_more (g : Game) (k m : Nat) (h : (mates g k).length = m + 2) : poisonCap g k = 15 + 5 * m := by
  simp [poisonCap, h]; omega

/-- THEOREM (104.3b/104.3d/704.5a/c unchanged outside shared-team games): the SBA round reads the
real player records and marks exactly the individual losers -/
theorem plain_view (g : Game) (hs : shared g = false) (he : empG g = false) : plView g = g.pls := by simp [plView, hs, he]
theorem plain_mark (g : Game) (hs : shared g = false) (he : empG g = false) :
    markPls g = g.pls.map (fun p => if SB.loses p then { p with lost := true } else p) := by simp [markPls, hs, he]

/-- no team variant: no shared life -/
theorem none_plain (g : Game) (h : g.team = none) : shared g = false := by simp [shared, h]

/-- THEOREM (104.2a/104.3g/810.8a): in a team game the machine's loop stops once every player still
in the game is on one team, whatever is input afterwards -/
theorem team_over (R : Rules) (ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (T : Nat → Nat)
    (hn : 2 ≤ R.table.n) (ht : s.cc.c.ps.s.g.team = some T) (q : Nat) (r : List Nat)
    (hal : alive R.table.n s.cc.c.ps.s.g = q :: r) (hone : ∀ p ∈ r, T p = T q) :
    grun R ctr cpy dest tgt legal X a is s = s := by
  apply over_final
  have : teamOver R.table.n s.cc.c.ps.s.g = true := by
    simp only [teamOver, ht, Option.isSome_some, Bool.true_and, hal, teamOf, List.all_eq_true, beq_iff_eq]
    exact hone
  simp [gameOver, hn, this]

/-- THEOREM (104.3g): with every member of all teams but one out, the game is over -/
theorem team_over_flag (n : Nat) (s : FC) (T : Nat → Nat) (hn : 2 ≤ n) (ht : s.cc.c.ps.s.g.team = some T)
    (q : Nat) (r : List Nat) (hal : alive n s.cc.c.ps.s.g = q :: r) (hone : ∀ p ∈ r, T p = T q) :
    gameOver n s = true := by
  have : teamOver n s.cc.c.ps.s.g = true := by
    simp only [teamOver, ht, Option.isSome_some, Bool.true_and, hal, teamOf, List.all_eq_true, beq_iff_eq]
    exact hone
  simp [gameOver, hn, this]

/-- THEOREM (104.2a team clause): while players of two different teams remain, the game goes on -/
theorem two_teams_go_on (n : Nat) (s : FC) (T : Nat → Nat) (ht : s.cc.c.ps.s.g.team = some T)
    (noneDraw : EffWinLose.globalDraw s.cc.c.ps.s.g = false) (p q : Nat) (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) (hd : T p ≠ T q) :
    gameOver n s = false := by
  cases h : gameOver n s
  · rfl
  · have := one_team n s h noneDraw p q hp hq; simp [teamOf, ht] at this; exact absurd this hd

/-- THEOREM (104.2a, 810.8a: the team wins together): when the game is over every player still in it
is on the same team -/
theorem winners_one_team (n : Nat) (s : FC) (h : gameOver n s = true)
    (noneDraw : EffWinLose.globalDraw s.cc.c.ps.s.g = false) (p q : Nat)
    (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) :
    teamOf s.cc.c.ps.s.g p = teamOf s.cc.c.ps.s.g q := one_team n s h noneDraw p q hp hq

/-- no team variant: the old individual stopping rule -/
theorem gameOver_plain (n : Nat) (s : FC) (h : s.cc.c.ps.s.g.team = none) :
    gameOver n s = (EffWinLose.globalDraw s.cc.c.ps.s.g ||
      (decide (2 ≤ n) && decide ((alive n s.cc.c.ps.s.g).length ≤ 1))) := by
  simp [gameOver, teamOver, h]


/-! ## 810.9/810.10 on the machine's shared totals -/

theorem cast_sum (F : Nat → Nat) : ∀ l : List Nat, (((l.map F).sum : Nat) : Int) = (l.map (fun j => (F j : Int))).sum
  | [] => by simp
  | j :: l => by simp only [List.map_cons, List.sum_cons]; rw [Int.natCast_add, cast_sum F l]

theorem sum_modify (f : SB.Pl → Int) (h : SB.Pl → SB.Pl) (d : Int) (hf : ∀ p, f (h p) = f p + d)
    (ps : List SB.Pl) (pl : Nat) (hpl : pl < ps.length) : ∀ l : List Nat,
    (l.map (fun j => ((ps.modify pl h)[j]?.map f).getD 0)).sum
      = (l.map (fun j => (ps[j]?.map f).getD 0)).sum + (l.count pl : Int) * d := by
  have pt : ∀ j, ((ps.modify pl h)[j]?.map f).getD 0 = (ps[j]?.map f).getD 0 + (if j = pl then d else 0) := by
    intro j; rw [List.getElem?_modify]
    by_cases hj : j = pl
    · subst hj; rw [List.getElem?_eq_getElem hpl]; simp [hf]
    · have : (pl = j) = False := by simp; omega
      cases ps[j]? <;> simp [hj, this]
  intro l; induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]; rw [ih, pt]
    by_cases hj : j = pl
    · subst hj; simp only [if_true, beq_self_eq_true]; push_cast; rw [Int.add_mul, Int.one_mul]
      generalize ((List.count j l : Nat) : Int) * d = c; omega
    · have : (j == pl) = false := by simp; omega
      simp only [hj, if_false, this]; simp [Int.add_assoc]

theorem count_mates (g : Game) (k pl : Nat) (hpl : pl < g.pls.length) :
    (mates g k).count pl = if teamOf g pl = teamOf g k then 1 else 0 := by
  have hn : (mates g k).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  rw [List.Nodup.count hn]; simp [mates, hpl]

theorem mates_eq {g g' : Game} (hl : g'.pls.length = g.pls.length) (ht : g'.team = g.team) (k : Nat) :
    mates g' k = mates g k := by simp [mates, teamOf, hl, ht]

theorem teamLife_modify (g g' : Game) (pl : Nat) (d : Int) (hpl : pl < g.pls.length) (ht : g'.team = g.team)
    (hp : ∃ h : SB.Pl → SB.Pl, (∀ p, (h p).life = p.life + d) ∧ g'.pls = g.pls.modify pl h) (k : Nat) :
    teamLife g' k = teamLife g k + (if teamOf g pl = teamOf g k then d else 0) := by
  obtain ⟨hf, hh, hp⟩ := hp
  have hl : g'.pls.length = g.pls.length := by simp [hp]
  unfold teamLife; rw [mates_eq hl ht, hp, sum_modify (·.life) hf d hh g.pls pl hpl, count_mates g k pl hpl]
  split <;> simp

theorem teamPoison_modify (g g' : Game) (pl n : Nat) (hpl : pl < g.pls.length) (ht : g'.team = g.team)
    (hp : g'.pls = g.pls.modify pl fun p => { p with poison := p.poison + n }) (k : Nat) :
    (teamPoison g' k : Int) = teamPoison g k + (if teamOf g pl = teamOf g k then (n : Int) else 0) := by
  have hl : g'.pls.length = g.pls.length := by simp [hp]
  have e : ∀ h : Game, (teamPoison h k : Int) = ((mates h k).map (fun j => (h.pls[j]?.map (fun p => (p.poison : Int))).getD 0)).sum := by
    intro h; unfold teamPoison; rw [cast_sum]
    congr 1; apply List.map_congr_left; intro j _; cases h.pls[j]? <;> simp
  rw [e, e, mates_eq hl ht, hp, sum_modify (fun p => (p.poison : Int)) _ n (fun _ => by simp) g.pls pl hpl, count_mates g k pl hpl]
  split <;> simp

section prim
variable {src pl : Nat} {g : Game}

theorem team_life (d : Int) : (prim src g (.life pl d)).team = g.team := by simp only [prim]; split <;> rfl
theorem team_dmg (n : Nat) (cmb : Bool) : (prim src g (.dmgPl pl n cmb)).team = g.team := by simp only [prim]; split <;> rfl
theorem team_poison (n : Nat) : (prim src g (.poison pl n)).team = g.team := by simp only [prim]; split <;> rfl

/-- THEOREM (810.9): life a player gains or loses on the machine is applied to that player's team's
shared life total, and to no other team's -/
theorem life_shared {d : Int} (h : liveP g pl = true) (hd : d ≠ 0) (k : Nat) :
    teamLife (prim src g (.life pl d)) k = teamLife g k + (if teamOf g pl = teamOf g k then d else 0) :=
  teamLife_modify g _ pl d (TeamR103.liveP_lt h) (team_life _) ⟨fun p => { p with life := p.life + d }, fun _ => rfl, by rw [TeamR103.life_pls]; simp [hd, h]⟩ k

/-- THEOREM (810.9): damage dealt to a player on the machine lowers that player's team's shared life total -/
theorem dmg_shared {n : Nat} {cmb : Bool} (h : liveP g pl = true) (hn : n ≠ 0) (k : Nat) :
    teamLife (prim src g (.dmgPl pl n cmb)) k = teamLife g k + (if teamOf g pl = teamOf g k then -(n : Int) else 0) :=
  teamLife_modify g _ pl _ (TeamR103.liveP_lt h) (team_dmg _ _) ⟨fun p => { p with life := p.life + -(n : Int), cdm := TeamR103.cdF g src n cmb p.cdm }, fun _ => rfl, by rw [TeamR103.dmg_pls]; simp [hn, h]⟩ k

/-- THEOREM (810.10): poison counters a player gets on the machine are shared by the team -/
theorem poison_shared {n : Nat} (h : liveP g pl = true) (k : Nat) :
    (teamPoison (prim src g (.poison pl n)) k : Int) = teamPoison g k + (if teamOf g pl = teamOf g k then (n : Int) else 0) :=
  teamPoison_modify g _ pl n (TeamR103.liveP_lt h) (team_poison _) (by rw [TeamR103.poison_pls]; simp [h]) k

end prim

/-- 810.10a: a player-specific effect reads the shared pool. -/
theorem poison_read_shared (g : Game) (player : Nat) (h : sharedPoison g = true) :
    poisonV g player = teamPoison g player := by
  simp [poisonV, h]

/-- 810.10a: an opponent-wide read counts each opposing pool once.
The seat list comes from the calling effect, which determines its scope. -/
def opponentsPoison (g : Game) (opponents : List Nat) : List Nat :=
  let seats := (opponents.filter (liveP g)).eraseDups
  if sharedPoison g then
    (seats.eraseDupsBy (fun a b => teamOf g a == teamOf g b)).map (poisonV g)
  else seats.map (poisonV g)

private def poisonExample : Game :=
  let player (poison : Nat) : SB.Pl :=
    { life := 15, poison := poison, drewEmpty := false, lost := false }
  { objs := []
    pls := [player 0, player 0, player 2, player 3, player 5, player 0]
    team := some (fun seat => seat / 2)
    tshare := true }

example : opponentsPoison poisonExample [2, 3, 4, 5] = [5, 5] := by decide

example : opponentsPoison { poisonExample with tshare := false } [2, 3, 4, 5] =
    [2, 3, 5, 0] := by decide

end CR.TeamR104

namespace CR.TeamR104
open CR CR.Gm CR.GameValidAll

/-- a Two-Headed Giant position, seats 0 and 1 against seats 2 and 3; seat 1 alone is below 1 life -/
def w2 : Game where
  objs := []
  pls := [⟨5, 0, false, false, [], [], false, [], true, true⟩, ⟨-3, 0, false, false, [], [], false, [], true, true⟩,
          ⟨10, 0, false, false, [], [], false, [], true, true⟩, ⟨-10, 0, false, false, [], [], false, [], true, true⟩]
  team := some (fun k => k / 2)
  tshare := true

/-- the hypotheses of `no_individual_loss` (seat 1) and `team_life_loses` (seat 3) hold in a concrete game -/
theorem w2_sat : shared w2 = true ∧ 0 < teamLife w2 1 ∧ teamPoison w2 1 < poisonCap w2 1 ∧ mateLost w2 1 = false
    ∧ teamLife w2 3 ≤ 0 := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩ <;> decide

end CR.TeamR104
