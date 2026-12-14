import CR.MultiR102
import CR.GameResult
/-!
# R103 (GAPS 373): teams over the whole-game loop: shared life/poison, team loss, team result

Leaf design (no hub edit, see GAPS 373): a team variant is data `TV` on top of R102's `MP`
(`M.team`): `shared` (810.4/810.10: life and poison counters are the team's), `tlim` (810.8d: 15).
* shared life (810.4/810.9): the team total is the SUM of its members' life fields. Damage, life
  loss and gain happen to each player individually (the loop's own `Prim.life/dmgPl`) and the
  result is applied to the team total: `life_team`, `dmg_team`, `*_other`.
* shared poison (810.10): likewise the sum of members' poison counters (`poison_team`).
* team loss (810.8a-d): after every accepted input, each live player whose team has lost (a
  member left the game, team life ≤ 0, or team poison ≥ tlim) concedes through the loop's own
  `FIn.concede` (810.8b: "the team leaves"). So a team run IS an ordinary run (`trun_lrun`) and
  every whole-game invariant holds (`tgated_ok`).
* team result (810.8a, 104.2a/104.4a team clauses): `tresult`.
Known machine gaps (GAPS 373): the individual 704.5a/c checks still run in `Gm.step` and the
loop's `gameOver` stops only at ≤ 1 live player (a 2-team game keeps looping after one team
lost); both need a hub edit.
-/
namespace CR.TeamR103
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain
open CR.MultiR102 CR.GameResult

structure TV where
  shared : Bool := true
  tlim : Nat := 15

/-- sum of `f` over the members of team t (seats counted from k) -/
def tsum (f : SB.Pl → Int) (team : Nat → Nat) (t : Nat) : Nat → List SB.Pl → Int
  | _, [] => 0
  | k, p :: ps => (if team k = t then f p else 0) + tsum f team t (k+1) ps

/-- 810.4: the team's shared life total -/
def tLife (M : MP) (g : Game) (t : Nat) : Int := tsum (·.life) M.team t 0 g.pls
/-- 810.10: the team's shared poison counters -/
def tPoison (M : MP) (g : Game) (t : Nat) : Int := tsum (fun p => (p.poison : Int)) M.team t 0 g.pls

theorem tsum_modify (f : SB.Pl → Int) (team : Nat → Nat) (t : Nat) (h : SB.Pl → SB.Pl) (d : Int)
    (hf : ∀ p, f (h p) = f p + d) : ∀ (ps : List SB.Pl) (k i : Nat),
    tsum f team t k (ps.modify i h) =
      tsum f team t k ps + (if i < ps.length ∧ team (k+i) = t then d else 0)
  | [], k, i => by simp [tsum]
  | p :: ps, k, 0 => by
    simp only [List.modify_zero_cons, tsum, hf, List.length_cons, Nat.add_zero]
    by_cases ht : team k = t <;> simp [ht] <;> omega
  | p :: ps, k, i+1 => by
    simp only [List.modify_succ_cons, tsum, List.length_cons]
    rw [tsum_modify f team t h d hf ps (k+1) i]
    have e : k + 1 + i = k + (i+1) := by omega
    rw [e]; by_cases hc : i < ps.length ∧ team (k + (i+1)) = t
    · have : i + 1 < ps.length + 1 ∧ team (k + (i+1)) = t := ⟨by omega, hc.2⟩
      simp only [hc, this, ite_true, and_self]; omega
    · have : ¬ (i + 1 < ps.length + 1 ∧ team (k + (i+1)) = t) := by
        intro h'; exact hc ⟨by omega, h'.2⟩
      simp only [hc, this, ite_false]; omega

theorem liveP_lt {g : Game} {pl : Nat} (h : liveP g pl = true) : pl < g.pls.length := by
  unfold liveP at h; cases hp : g.pls[pl]? with
  | none => simp [hp] at h
  | some x => exact (List.getElem?_eq_some_iff.mp hp).1

/-- R108: the commander-damage tally change of one damage event (identity unless combat damage from a commander) -/
def cdF (g : Game) (src n : Nat) (cmb : Bool) (c : List (Nat × Nat)) : List (Nat × Nat) :=
  match (if cmb then cmdKey g src else none) with
  | none => c
  | some k => addCdm k n c

section life
variable {M : MP} {src pl : Nat} {g : Game}

theorem life_pls (d : Int) : (prim src g (.life pl d)).pls =
    if d = 0 ∨ !liveP g pl then g.pls else g.pls.modify pl fun p => { p with life := p.life + d } := by
  simp only [prim]; split <;> rfl
theorem dmg_pls (n : Nat) (cmb : Bool) : (prim src g (.dmgPl pl n cmb)).pls =
    if n = 0 ∨ !liveP g pl then g.pls else g.pls.modify pl fun p => { p with life := p.life + -(n : Int), cdm := cdF g src n cmb p.cdm } := by
  simp only [prim]; split
  · rfl
  · simp only [cdmRec_eq, cdmPls, cdF, setLife]
    cases hk : (if cmb = true then cmdKey g src else none) <;> simp only [hk] <;>
      (apply List.ext_getElem?; intro i; simp only [List.getElem?_modify]; by_cases h : pl = i <;> simp [h, Function.comp_def])
theorem poison_pls (n : Nat) : (prim src g (.poison pl n)).pls =
    if !liveP g pl then g.pls else g.pls.modify pl fun p => { p with poison := p.poison + n } := by
  cases n with
  | zero => rw [modify_poison_zero]; simp [prim]
  | succ n => cases hp : liveP g pl <;> simp [prim, hp]

/-- 810.9: life gained or lost by one player is applied to that player's team total -/
theorem life_team {d : Int} (h : liveP g pl = true) (hd : d ≠ 0) :
    tLife M (prim src g (.life pl d)) (M.team pl) = tLife M g (M.team pl) + d := by
  have hl := liveP_lt h
  simp only [tLife, life_pls, hd, h, false_or, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [tsum_modify _ _ _ _ d (fun p => rfl)]; simp [hl]

/-- 810.9: and no other team's total moves -/
theorem life_other {d : Int} {t : Nat} (ht : M.team pl ≠ t) :
    tLife M (prim src g (.life pl d)) t = tLife M g t := by
  simp only [tLife, life_pls]; split
  · rfl
  · rw [tsum_modify _ _ _ _ d (fun p => rfl)]; simp [ht]

/-- 810.9: damage dealt to one player is applied to that player's team total -/
theorem dmg_team {n : Nat} {cmb : Bool} (h : liveP g pl = true) (hn : n ≠ 0) :
    tLife M (prim src g (.dmgPl pl n cmb)) (M.team pl) = tLife M g (M.team pl) - n := by
  have hl := liveP_lt h
  simp only [tLife, dmg_pls, hn, h, false_or, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [tsum_modify _ _ _ _ (-(n : Int)) (fun p => rfl)]; simp [hl]; omega

/-- 810.9: damage to a player of another team leaves this team's total alone -/
theorem dmg_other {n : Nat} {cmb : Bool} {t : Nat} (ht : M.team pl ≠ t) :
    tLife M (prim src g (.dmgPl pl n cmb)) t = tLife M g t := by
  simp only [tLife, dmg_pls]; split
  · rfl
  · rw [tsum_modify _ _ _ _ _ (fun p => rfl)]; simp [ht]

/-- 810.10: poison counters a player gets are shared by the team -/
theorem poison_team {n : Nat} (h : liveP g pl = true) :
    tPoison M (prim src g (.poison pl n)) (M.team pl) = tPoison M g (M.team pl) + n := by
  have hl := liveP_lt h
  simp only [tPoison, poison_pls, h, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [tsum_modify _ _ _ _ (n : Int) (fun p => by simp)]; simp [hl]

/-- 810.10: and only by that team -/
theorem poison_other {n t : Nat} (ht : M.team pl ≠ t) :
    tPoison M (prim src g (.poison pl n)) t = tPoison M g t := by
  simp only [tPoison, poison_pls]; split
  · rfl
  · rw [tsum_modify _ _ _ _ (n : Int) (fun p => by simp)]; simp [ht]

/-- 810.9 (119.3 with 800.4a): a player who left changes no team total -/
theorem life_gone {d : Int} {t : Nat} (h : liveP g pl = false) :
    tLife M (prim src g (.life pl d)) t = tLife M g t := by simp [tLife, life_pls, h]
end life

/-! ## team loss (810.8) -/

/-- 810.8a/c/d: team t has lost: a member left the game, or (shared variant) the team life is 0 or
less, or the team has `tlim` or more poison counters -/
def teamLost (V : TV) (M : MP) (n : Nat) (g : Game) (t : Nat) : Bool :=
  (List.range n).any (fun k => M.team k == t && decide (k < g.pls.length) && !inGame g k) ||
  (V.shared && (decide (tLife M g t ≤ 0) || decide ((V.tlim : Int) ≤ tPoison M g t)))

/-- the players the team rule makes leave now: live players of a lost team -/
def fixQ (V : TV) (M : MP) (n : Nat) (g : Game) : List Nat :=
  (List.range n).filter (fun q => inGame g q && teamLost V M n g (M.team q))

section run
variable (V : TV) (M : MP) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- 810.8b: a team's players leave together (each concedes through the loop's own input) -/
def tfix (s : FC) : List FIn := (fixQ V M R.table.n (gOf s)).map FIn.concede

/-- one team step: the gated input, then the team rule -/
def tstep (s : FC) (i : FIn) : FC :=
  let s1 := mstep M R ctr cpy dest tgt legal X a s i
  lrun R ctr cpy dest tgt legal X a (tfix V M R s1) s1

def trun (is : List FIn) (s : FC) : FC := is.foldl (tstep V M R ctr cpy dest tgt legal X a) s

/-- the ordinary inputs a team run amounts to -/
def tacc : List FIn → FC → List FIn
  | [], _ => []
  | i :: is, s =>
    let s1 := mstep M R ctr cpy dest tgt legal X a s i
    accepted M R ctr cpy dest tgt legal X a [i] s ++ tfix V M R s1 ++
      tacc is (tstep V M R ctr cpy dest tgt legal X a s i)

theorem lrun_append (l1 l2 : List FIn) (s : FC) :
    lrun R ctr cpy dest tgt legal X a (l1 ++ l2) s =
      lrun R ctr cpy dest tgt legal X a l2 (lrun R ctr cpy dest tgt legal X a l1 s) := by
  simp [lrun, List.foldl_append]

/-- 810.1/810.8: a team run is an ordinary run of the loop -/
theorem trun_lrun : ∀ (is : List FIn) (s : FC),
    trun V M R ctr cpy dest tgt legal X a is s =
      lrun R ctr cpy dest tgt legal X a (tacc V M R ctr cpy dest tgt legal X a is s) s
  | [], _ => rfl
  | i :: is, s => by
    simp only [trun, List.foldl_cons, tacc]
    rw [lrun_append, lrun_append, ← mrun_lrun]
    exact trun_lrun is _
end run

/-- 810.1: under any team variant every whole-game invariant holds -/
theorem tgated_ok (V : TV) (M : MP) (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (is : List FIn) : GameOK R.table.n (trun V M R ctr cpy dest tgt legal X a is s) := by
  rw [trun_lrun]; exact no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs _

section fix
variable {V : TV} {M : MP} {n : Nat} {g : Game}

/-- 810.8a: once a member has left, every live teammate is made to leave -/
theorem mate_left {k q : Nat} (hk : k < n) (hq : q < n) (hl : k < g.pls.length) (hout : inGame g k = false)
    (ht : M.team k = M.team q) (hin : inGame g q = true) : q ∈ fixQ V M n g := by
  simp only [fixQ, List.mem_filter, List.mem_range]; refine ⟨hq, ?_⟩
  simp only [hin, Bool.true_and, teamLost, Bool.or_eq_true, List.any_eq_true]
  left; exact ⟨k, by simp [hk], by simp [← ht, hl, hout]⟩

/-- 810.8c: a team at 0 life or less leaves (shared variant) -/
theorem team_life0 {q : Nat} (hV : V.shared = true) (hq : q < n) (hin : inGame g q = true)
    (h0 : tLife M g (M.team q) ≤ 0) : q ∈ fixQ V M n g := by
  simp [fixQ, teamLost, hq, hin, hV, h0]

/-- 810.8d: a team with tlim (15) or more poison counters leaves -/
theorem team_poison {q : Nat} (hV : V.shared = true) (hq : q < n) (hin : inGame g q = true)
    (h0 : (V.tlim : Int) ≤ tPoison M g (M.team q)) : q ∈ fixQ V M n g := by
  simp [fixQ, teamLost, hq, hin, hV, h0]

/-- 810.8a: the team rule never removes a player of a team that has not lost -/
theorem fix_only_lost {q : Nat} (h : q ∈ fixQ V M n g) : teamLost V M n g (M.team q) = true ∧ inGame g q = true := by
  simp only [fixQ, List.mem_filter] at h; simp_all

/-- 810.8a: an individual's loss does not end the team's turn alone: with nobody out and the
team totals positive and below the limit, the team rule does nothing -/
theorem fix_nil (hall : ∀ k, k < n → k < g.pls.length → inGame g k = true)
    (hok : ∀ q, q < n → V.shared = true → 0 < tLife M g (M.team q) ∧ tPoison M g (M.team q) < V.tlim) :
    fixQ V M n g = [] := by
  simp only [fixQ, List.filter_eq_nil_iff, List.mem_range]
  intro q hq hc
  simp only [Bool.and_eq_true] at hc
  have h2 := hc.2; simp only [teamLost, Bool.or_eq_true, List.any_eq_true] at h2
  rcases h2 with ⟨k, hk, hk2⟩ | h2
  · simp only [List.mem_range] at hk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hk2
    have := hall k hk hk2.1.2; simp_all
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
    have := hok q hq h2.1; rcases h2.2 with h | h <;> omega
end fix

/-! ## team result (810.8a with 104.2a/104.4a) -/

/-- the teams still in the game -/
def liveTeams (M : MP) (n : Nat) (g : Game) : List Nat := (GameValidAll.alive n g).map M.team

inductive TRes where
  | win (t : Nat)
  | draw
  | ongoing
deriving DecidableEq

/-- 810.8a/104.2a: a team wins when every live player is on it; 104.4a: nobody left = draw -/
def tresult (M : MP) (n : Nat) (g : Game) : TRes :=
  if EffWinLose.globalDraw g then .draw else
  match GameValidAll.alive n g with
  | [] => .draw
  | p :: ps => if ps.all (fun q => M.team q == M.team p) then .win (M.team p) else .ongoing

/-- 104.4a/810.8a: all players gone at once = a draw -/
theorem tdraw {M : MP} {n : Nat} {g : Game} (h : GameValidAll.alive n g = []) : tresult M n g = .draw := by
  by_cases hd : EffWinLose.globalDraw g <;> simp [tresult, h, hd]

/-- 810.8a/104.2a: if all live players are teammates, their team wins -/
theorem twin {M : MP} {n g p} {ps : List Nat} (h : GameValidAll.alive n g = p :: ps)
    (hall : ∀ q ∈ ps, M.team q = M.team p) (hd : EffWinLose.globalDraw g = false) :
    tresult M n g = .win (M.team p) := by
  simpa [tresult, h, hd] using hall

/-- 810.8a: the winning team has a player still in the game -/
theorem twin_alive {M : MP} {n g t} (h : tresult M n g = .win t) : ∃ p ∈ GameValidAll.alive n g, M.team p = t := by
  unfold tresult at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i p ps hp; split at h
    · cases h; exact ⟨p, by simp [hp], rfl⟩
    · cases h

/-- 810.8a: every live player is on the winning team (no player of another team wins too) -/
theorem twin_all {M : MP} {n g t} (h : tresult M n g = .win t) : ∀ q ∈ GameValidAll.alive n g, M.team q = t := by
  unfold tresult at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i p ps hp; split at h
    · rename_i hall; cases h; intro q hq; rw [hp] at hq
      simp only [List.mem_cons] at hq; rcases hq with rfl | hq
      · rfl
      · simpa using (List.all_eq_true.mp hall) q hq
    · cases h

/-- 810.8a: two live players of different teams: the game goes on -/
theorem tongoing {M : MP} {n g p q} (hp : p ∈ GameValidAll.alive n g) (hq : q ∈ GameValidAll.alive n g)
    (ht : M.team p ≠ M.team q) (hd : EffWinLose.globalDraw g = false) : tresult M n g = .ongoing := by
  cases h : tresult M n g with
  | win t => have a := twin_all h p hp; have b := twin_all h q hq; exact absurd (a.trans b.symm) ht
  | draw =>
    exfalso; simp only [tresult, hd, Bool.false_eq_true, ite_false] at h; split at h
    · rename_i hn; rw [hn] at hp; simp at hp
    · split at h <;> cases h
  | ongoing => rfl

/-- 104.2a as the free-for-all case: each player its own team, the last one wins -/
theorem ffa_win {n g p} (h : GameValidAll.alive n g = [p])
    (hd : EffWinLose.globalDraw g = false) : tresult {} n g = .win p := by
  simp [tresult, h, hd]

end CR.TeamR103
