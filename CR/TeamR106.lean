import CR.TeamR105
import CR.TeamRun
import CR.GameCosts
set_option linter.deprecated false
set_option linter.unusedVariables false
/-!
# R106 (GAPS 373): harvest of the R106 hub edit

* the variant structure (Game.team / tshare / emp) is fixed for the whole game (`CR.TeamRun`, from
  BookOnly now fixing it): run-level 810.8 team losses on every reachable state;
* 810.9a/810.9b: costs and amounts read the team's life total in a shared-team game;
* 809.5b/104.3i: Emperor variant, a team whose emperor has lost loses (Gm.step's view `ev`);
  809.5a/104.2d: a team whose emperor won (every rival out) has won.
-/
namespace CR.TeamR106
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.TeamR104 CR.TeamRun

open CR.MultiR102

/-- Teams supply their players in seating order. In an even-sized team,
the emperor takes the first of the two central seats. -/
def emperorSeat (members team : Nat) : Nat := team * members + (members - 1) / 2

private def emperorAt (members seat : Nat) : Bool :=
  seat == emperorSeat members (seat / members)

private def emperorRangeEnough (teams members player radius : Nat) : Bool :=
  let seats := List.range (teams * members)
  let opposingGenerals := seats.filter fun seat =>
    seat / members != player / members && !emperorAt members seat
  let required := if emperorAt members player then 2 else 1
  decide (required ≤ (opposingGenerals.filter (inRange seats radius player)).length)

/-- 809.6a: find the smallest initial range reaching the required
number of opposing generals. The radius is measured on the initial ring. -/
def emperorInitialRange (teams members player : Nat) : Option Nat :=
  (List.range (teams * members)).find? (emperorRangeEnough teams members player)

theorem emperor_initial_range_minimal (teams members player radius : Nat)
    (found : emperorInitialRange teams members player = some radius) :
    emperorRangeEnough teams members player radius = true ∧
      ∀ smaller < radius, emperorRangeEnough teams members player smaller = false := by
  obtain ⟨enough, index, _, atIndex, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
  rw [List.getElem_range] at atIndex
  subst index
  refine ⟨enough, fun smaller shorter => ?_⟩
  have prior := earlier smaller shorter
  rw [List.getElem_range] at prior
  cases answer : emperorRangeEnough teams members player smaller <;> simp_all

private def emperorOptions (teams members : Nat) : MP :=
  let team := fun player => player / members
  if members == 3 then empMP (emperorAt members) team
  else { rng := emperorInitialRange teams members, team := team, adjOnly := true }

private def emperorRangesValid (teams members : Nat) : Bool :=
  let seats := List.range (teams * members)
  let emperors := (List.range teams).map (emperorSeat members)
  let ranges := (emperorOptions teams members).rng
  seats.all (fun player => (ranges player).isSome) &&
    emperors.all (fun emperor => emperors.all (fun other =>
      emperor == other || !(ranges emperor).any (fun radius => inRange seats radius emperor other)))

/-- 809.1–4 and 809.6: configure the seating and turn starter. The
caller supplies the team selected by the pregame random procedure. -/
def setupEmperor (g : Game) (teams members startingTeam : Nat) : Option (Game × MP × Nat) :=
  if 2 ≤ teams ∧ 3 ≤ members ∧ startingTeam < teams ∧ g.pls.length = teams * members ∧
      (members = 3 ∨ emperorRangesValid teams members = true) then
    let configured := { g with
      team := some (fun player => player / members)
      emp := some (emperorSeat members)
      tshare := false }
    some (configured, emperorOptions teams members, emperorSeat members startingTeam)
  else none

theorem emperor_setup_roles (g configured : Game) (teams members startingTeam first player : Nat)
    (options : MP) (setup : setupEmperor g teams members startingTeam = some (configured, options, first)) :
    configured.emp = some (emperorSeat members) ∧
      teamOf configured player = player / members ∧ first = emperorSeat members startingTeam := by
  unfold setupEmperor at setup
  split at setup
  · cases setup
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem emperor_setup_size (g configured : Game) (teams members startingTeam first : Nat)
    (options : MP) (setup : setupEmperor g teams members startingTeam = some (configured, options, first)) :
    2 ≤ teams ∧ 3 ≤ members ∧ startingTeam < teams ∧ configured.pls.length = teams * members := by
  unfold setupEmperor at setup
  split at setup
  · rename_i valid
    cases setup
    exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1⟩
  · contradiction

example : (List.range 4).map (emperorInitialRange 2 4) =
    [some 1, some 3, some 2, some 1] := by decide

private def emperorExample : Game :=
  { objs := [], pls := List.replicate 8 { life := 20, poison := 0, drewEmpty := false, lost := false } }

example : (setupEmperor emperorExample 2 4 1).map (fun (_, options, first) =>
    (first, options.rng first, options.adjOnly)) = some (5, some 3, true) := by decide

/-! ## the variant is fixed for the whole game -/

theorem lrun_variant (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.team = s.cc.c.ps.s.g.team ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.tshare = s.cc.c.ps.s.g.tshare ∧
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.emp = s.cc.c.ps.s.g.emp := by
  have h := lrun_tr R ctr cpy dest tgt legal X a is s
  unfold TR Game.tk at h
  simp only [Prod.mk.injEq] at h
  exact h

/-- THEOREM (810.1/810.4 over whole games): a Two-Headed Giant game stays one for every input sequence -/
theorem lrun_shared (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    shared (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g = shared s.cc.c.ps.s.g := by
  obtain ⟨h1, h2, _⟩ := lrun_variant R ctr cpy dest tgt legal X a is s
  simp only [shared, h1, h2]

/-- THEOREM (809.5 over whole games): an Emperor game stays one for every input sequence -/
theorem lrun_empG (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    empG (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g = empG s.cc.c.ps.s.g := by
  obtain ⟨h1, h2, h3⟩ := lrun_variant R ctr cpy dest tgt legal X a is s
  simp only [empG, shared, h1, h2, h3]

/-- THEOREM (810.8c on every reachable state): in a game started as Two-Headed Giant, whatever the
inputs, a player whose team's life total is 0 or less loses in the next SBA round -/
theorem run_team_life_loses (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (hs : shared s.cc.c.ps.s.g = true)
    (k : Nat) (p : SB.Pl) (hk : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.pls[k]? = some p)
    (hin : p.lost = false) (hL : teamLife (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g k ≤ 0) :
    ∃ q, (step (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g).pls[k]? = some q ∧ q.lost = true :=
  team_life_loses _ k p (by rw [lrun_shared]; exact hs) hk hin hL

/-- THEOREM (810.8d on every reachable state): the team poison limit decides, whatever the inputs -/
theorem run_team_poison_loses (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC)
    (k : Nat) (p : SB.Pl) (hk : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.pls[k]? = some p)
    (hs : sharedPoison (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g = true)
    (hin : p.lost = false)
    (hP : poisonCap (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g k ≤ teamPoison (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g k) :
    ∃ q, (step (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g).pls[k]? = some q ∧ q.lost = true :=
  team_poison_loses _ k p hs hk hin hP

/-! ## 810.9a/810.9b: costs read the team's life total -/

/-- THEOREM (810.9a/810.9b with 119.4): in a shared-team game a life payment of n > 0 can be made
when the team has enough life and the payment is not prohibited -/
theorem pay_life_team (g : Game) (pl n : Nat) (hs : shared g = true) (hn : 0 < n) :
    canPay g pl (.life n) = (decide ((n : Int) ≤ teamLife g pl) &&
      !ReplGame.costProhibited g (.prim pl (.life pl (-(n : Int))))) := by
  have : (n == 0) = false := by simp; omega
  simp [canPay, lifeOf, lifeV, hs, this]

/-- THEOREM (119.4b in Two-Headed Giant, 810.9b): paying 0 life is always possible -/
theorem pay_zero_team (g : Game) (pl : Nat) : canPay g pl (.life 0) = true := by simp [canPay]

/-- THEOREM (810.9a, ward costs): a "pay N life" positive ward life cost is refused when the team total is below N,
and zero life can always be paid -/
theorem ward_life_team (g : Game) (pl n : Nat) (m : Mana) (ids : List Nat) (hs : shared g = true)
    (hc : ReplGame.traceG g (.prim 0 (.life pl (-(n : Int)))) = []) :
    wpstep pl g m ids (.life n) =
      if n = 0 ∨ (n : Int) ≤ teamLife g pl then some (.prims 0 [.life pl (-(n : Int))], m, ids) else none := by
  by_cases hn : n = 0 <;> simp [wpstep, hn, lifeAt, lifeV, hs, resolveWardPart_original _ _ _ _ hc]

/-- THEOREM (810.9a, amounts): "X = [a player's] life total" counts the team's life total -/
theorem kx_life_team (g : Game) (src pl : Nat) (p : KPl) (hs : shared g = true) :
    (KX.life p).eval g src pl = (teamLife g (p.at g src pl)).toNat := by
  simp [KX.eval, lifeV, hs]

/-- THEOREM (810.9a converse / 119): outside shared-team games the player's own total is read -/
theorem pay_life_own (g : Game) (pl n : Nat) (q : SB.Pl) (hs : shared g = false) (hq : g.pls[pl]? = some q) (hn : 0 < n) :
    canPay g pl (.life n) = (decide ((n : Int) ≤ q.life) &&
      !ReplGame.costProhibited g (.prim pl (.life pl (-(n : Int))))) := by
  have : (n == 0) = false := by simp; omega
  simp [canPay, lifeOf, lifeV, hs, hq, this]

/-! ## 809.5: the Emperor variant -/

theorem evl_get (g : Game) : ∀ (i j : Nat) (ps : List SB.Pl), (evl g i ps)[j]? = (ps[j]?).map (ev g (i+j))
  | _, _, [] => by simp [evl]
  | i, 0, p :: ps => by simp [evl]
  | i, j+1, p :: ps => by
    simp only [evl, List.getElem?_cons_succ]; rw [evl_get g (i+1) j ps]; simp [Nat.add_assoc, Nat.add_comm 1 j]

theorem emk_get (g : Game) : ∀ (i j : Nat) (ps : List SB.Pl),
    (emk g i ps)[j]? = (ps[j]?).map (fun p => if SB.loses (ev g (i+j) p) then { p with lost := true } else p)
  | _, _, [] => by simp [emk]
  | i, 0, p :: ps => by simp [emk]
  | i, j+1, p :: ps => by
    simp only [emk, List.getElem?_cons_succ]; rw [emk_get g (i+1) j ps]; simp [Nat.add_assoc, Nat.add_comm 1 j]

theorem ev_loses (g : Game) (k : Nat) (p : SB.Pl) (hin : p.lost = false) (hE : empLost g k = true) :
    SB.loses (ev g k p) = true := by
  simp [SB.loses, ev, hin, hE]

theorem emp_applies (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = false) (he : empG g = true)
    (hk : g.pls[k]? = some p) (hl : SB.loses (ev g k p) = true) : applies g = true := by
  have : (plView g).any SB.loses = true := by
    apply List.any_eq_true.mpr; refine ⟨ev g k p, ?_, hl⟩
    simp only [plView, hs, he, if_true, if_false, Bool.false_eq_true]
    have e : (evl g 0 g.pls)[k]? = some (ev g k p) := by rw [evl_get]; simp [hk]
    exact List.mem_of_getElem? e
  simp [applies, SB.applies, bfView, bfViewB, this]

/-- the record seat k has after an SBA round of an Emperor game -/
theorem emp_step_get (g : Game) (k : Nat) (p : SB.Pl) (hs : shared g = false) (he : empG g = true)
    (hk : g.pls[k]? = some p) (ha : applies g = true) :
    (step g).pls[k]? = some (if SB.loses (ev g k p) then { p with lost := true } else p) := by
  simp only [step, ha, if_true, markPls, hs, he, if_false, Bool.false_eq_true]; rw [emk_get]; simp [hk]

/-- THEOREM (809.5b, 104.3i): in an Emperor game, once a team's emperor has lost, every other player
on that team still in the game loses in the next SBA round -/
theorem emperor_lost_team_loses (g : Game) (k : Nat) (p : SB.Pl) (he : empG g = true)
    (hk : g.pls[k]? = some p) (hin : p.lost = false) (hE : empLost g k = true) :
    ∃ q, (step g).pls[k]? = some q ∧ q.lost = true := by
  have hs : shared g = false := by
    unfold empG at he; cases h : shared g <;> simp_all
  have hl := ev_loses g k p hin hE
  rw [emp_step_get g k p hs he hk (emp_applies g k p hs he hk hl), if_pos hl]; exact ⟨_, rfl, rfl⟩

/-- THEOREM (809.5b on every reachable state of an Emperor game, whatever the inputs) -/
theorem run_emperor_lost (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (he : empG s.cc.c.ps.s.g = true)
    (k : Nat) (p : SB.Pl) (hk : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.pls[k]? = some p)
    (hin : p.lost = false) (hE : empLost (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g k = true) :
    ∃ q, (step (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g).pls[k]? = some q ∧ q.lost = true :=
  emperor_lost_team_loses _ k p (by rw [lrun_empG]; exact he) hk hin hE

/-- THEOREM (809.5 "all other rules for ending the game also apply"): in an Emperor game a player
whose emperor is still in loses by the ordinary 704.5a test on their own record -/
theorem emperor_in_own_rules (g : Game) (k : Nat) (p : SB.Pl) (he : empG g = true)
    (hk : g.pls[k]? = some p) (hE : empLost g k = false) (ha : applies g = true) :
    (step g).pls[k]? = some (if SB.loses p then { p with lost := true } else p) := by
  have hs : shared g = false := by
    unfold empG at he; cases h : shared g <;> simp_all
  rw [emp_step_get g k p hs he hk ha]
  have : ev g k p = p := by simp [ev, hE]
  rw [this]

/-- THEOREM (809.5a, 104.2d): in an Emperor game, once every player not on the emperor's team has
left, the game is over and every remaining player is on the emperor's team (that team wins) -/
theorem emperor_team_wins (n : Nat) (s : FC) (T E : Nat → Nat) (hn : 2 ≤ n) (ht : s.cc.c.ps.s.g.team = some T)
    (hE : s.cc.c.ps.s.g.emp = some E) (t : Nat) (hq : E t ∈ alive n s.cc.c.ps.s.g) (hTE : T (E t) = t)
    (hleft : ∀ p, T p ≠ t → p ∉ alive n s.cc.c.ps.s.g) :
    gameOver n s = true ∧ ∀ p ∈ alive n s.cc.c.ps.s.g, T p = t := by
  have := CR.TeamR105.rivals_left n s T hn ht (E t) hq (fun p hp => hleft p (by rw [hTE] at hp; exact hp))
  exact ⟨this.1, fun p hp => (this.2 p hp).trans hTE⟩

/-! ## 800.2 / 810.5 / 809.7: one variant, resources not shared -/

/-- THEOREM (800.2: a game uses one variant): whatever happens, the variant a game was set up with
(teams, shared life, emperors) is the one it ends with -/
theorem one_variant (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.tk = s.cc.c.ps.s.g.tk :=
  lrun_tr R ctr cpy dest tgt legal X a is s

/-- THEOREM (810.5): in Two-Headed Giant only life is shared: every other cost action (cards in hand,
permanents, graveyard, counters) is judged exactly as if the team shared nothing -/
theorem only_life_shared (g : Game) (pl : Nat) (c : CAct) (hc : ∀ n, c ≠ .life n) :
    canPay g pl c = canPay { g with tshare := false } pl c := by
  cases c with
  | life n => exact absurd rfl (hc n)
  | _ => rfl

set_option maxHeartbeats 1200000 in
/-- THEOREM (809.7): in the Emperor variant nothing is shared: every cost is judged as in the same
game without emperors -/
theorem emperor_no_share (g : Game) (pl : Nat) (c : CAct) :
    canPay g pl c = canPay { g with emp := none } pl c := by
  cases c <;> rfl

/-- an Emperor game (two teams of three, emperors in the middle seats 1 and 4) whose first emperor has
lost: the hypotheses of `emperor_lost_team_loses` hold for seat 0 -/
def we : Game where
  objs := []
  pls := [⟨20, 0, false, false, [], [], false, [], true, true⟩, ⟨0, 0, false, true, [], [], false, [], true, true⟩, ⟨20, 0, false, false, [], [], false, [], true, true⟩,
          ⟨20, 0, false, false, [], [], false, [], true, true⟩, ⟨20, 0, false, false, [], [], false, [], true, true⟩, ⟨20, 0, false, false, [], [], false, [], true, true⟩]
  team := some (fun k => k / 3)
  emp := some (fun t => 3 * t + 1)

theorem we_sat : empG we = true ∧ empLost we 0 = true ∧ (we.pls[0]?.map (·.lost)) = some false := by decide

end CR.TeamR106
