import CR.EffWinLose
import CR.GameValidStack
import CR.GameLand
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.GameValidAllP1
import CR.GameValidAllP2
import CR.GameValidAllP3
import CR.GameValidAllP4
import CR.GameValidAllP5
import CR.FaceStep
-- part 6 of CR.GameValidAll (lines 1359-1628 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- the overlay of 115.7 target changes is the identity when no change names the spell -/
theorem retgtL_none (rows : List (List Int)) (id : Nat) (h : ∀ r ∈ rows, r.take 1 ≠ [Int.ofNat id]) :
    ∀ (j : Nat) (ts : List Tgt), retgtL rows id j ts = ts
  | _, [] => rfl
  | j, t :: ts => by
    have e : (rows.filter (fun r => r.take 2 == [Int.ofNat id, Int.ofNat j])) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr he
      have h1 := h r hr
      simp only [beq_iff_eq] at he
      apply h1
      have := congrArg (List.take 1) he
      simpa [List.take_take] using this
    simp only [retgtL, retgtAt, e, List.getLast?_nil, retgtL_none rows id h (j + 1) ts]

/-- 601.2c: a spell cast with choices resolves with the targets chosen for it (W2: unless a 115.7
effect changed them: no ext 52 row names the spell) -/
theorem tgtC_chosen (s : FC) (tgt) (id : Nat) (c : Nat × Nat × List Tgt) (h : s.chs.lookup id = some c)
    (hn : ∀ r ∈ s.cc.c.ps.s.g.ext 52, r.take 1 ≠ [Int.ofNat id]) :
    tgtC s tgt (id, 0) = c.2.2 := by
  simp [tgtC, h, retgtL_none _ id hn 0 c.2.2]

/-- 601.2b: ... and with the effect of its chosen mode and X -/
theorem effChosen_chosen (R : Rules) (chs kicks) (id : Nat) (c : Nat × Nat × List Tgt) (h : chs.lookup id = some c) :
    effChosen R chs kicks (id, 0) = R.effMX (id, 0) c.1 c.2.1 ((kicks.lookup id).getD []) := by
  simp [effChosen, h]

/-- 601.2d: a spell cast with a division resolves with the effect for that division -/
theorem effChosen_div (R : Rules) (chs kicks dvs) (id : Nat) (c : Nat × Nat × List Tgt) (d : List Nat)
    (h : chs.lookup id = some c) (hd : dvs.lookup id = some d) (hne : d ≠ []) :
    effChosen R chs kicks (id, 0) dvs = R.effDv (id, 0) c.1 c.2.1 ((kicks.lookup id).getD []) d := by
  cases d with
  | nil => exact absurd rfl hne
  | cons a t => simp [effChosen, h, hd]

/-- spells cast without recorded choices, and abilities, resolve exactly as before -/
theorem effChosen_plain (R : Rules) (chs kicks) (k : Nat × Nat) (h : chs.lookup k.1 = none ∨ k.2 ≠ 0) :
    effChosen R chs kicks k = R.eff k := by
  unfold effChosen; rcases h with h | h
  · split <;> simp [h]
  · simp [h]
/-- 707.10: a copy of a spell is marked as a copy, so once it leaves the stack it ceases -/
theorem copy_marked (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false) (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (copyWG s t c).g.objs, x.copy = true ∧ x.p.id = s.g.fresh ∧ x.zone = .stack := by
  unfold copyWG; rw [if_neg (by simp [hc]), copySource_live, hf]
  exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, (by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2)⟩

/-! ## 506.3 attack targets: players, planeswalkers, battles -/

/-- THEOREM (506.3, 508.1b): after an attack declaration, every attacking creature attacks a
legal target — an opponent at the table, a planeswalker an opponent controls, or a battle an
opponent protects -/
theorem attack_targets_legal (R ctr cpy dest tgt legal X ap as) (s : CC) (a : Nat)
    (ha : a ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).atk) :
    atkTgtOK s.c.ps.s.g s.prot R.table.n ap
      ((CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).dfd a) = true := by
  simp only [CMove.apply0, attackersOK, List.mem_filter] at ha ⊢
  obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha.1
  cases hf : (as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).find? (·.1 == a) with
  | none =>
    exact absurd (List.find?_eq_none.mp hf x hx) (by simp [hxa])
  | some y =>
    have hy := List.mem_of_find?_eq_some hf
    simp only [Option.map_some, Option.getD_some]
    exact (List.mem_filter.mp hy).2

/-- 102.3 and 508.1b: every accepted attack declaration has a live
defending opponent, including when a permanent is the announced target. -/
theorem attack_declared_defender (R ctr cpy dest tgt legal X ap as) (s : CC) (a : Nat)
    (ha : a ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).atk) :
    ∃ d, defOf s.c.ps.s.g s.prot
        ((CMove.apply0 R ctr cpy dest tgt legal X (.attackAt ap as) s).dfd a) = some d ∧
      opposingTeam s.c.ps.s.g ap d = true ∧ liveP s.c.ps.s.g d = true ∧ d < R.table.n := by
  have h := attack_targets_legal R ctr cpy dest tgt legal X ap as s a ha
  simp only [atkTgtOK, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, d, hd, ⟨hop, hlive⟩, hseat⟩ := h
  exact ⟨d, hd, hop, hlive, hseat⟩

/-- THEOREM (509.1a, 802.4): every block was made by an untapped creature of the player
defending against that attacker: the attacked player, the attacked planeswalker's controller
or the attacked battle's protector (or, if that planeswalker/battle is gone, 506.4c, the
defending player declared for it, 508.5) -/
theorem block_by_defender (R ctr cpy dest tgt legal X dp B) (s : CC) (b : Nat × Nat)
    (hb : b ∈ (CMove.apply0 R ctr cpy dest tgt legal X (.block dp B) s).blk) :
    ∃ d, blkDef s b.2 = some d ∧ b.1 ∈ blockersOf s.c.ps.s.g d := by
  simp only [CMove.apply0, List.mem_filter, Option.any_eq_true] at hb
  obtain ⟨_, d, hd, he⟩ := hb
  simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at he
  obtain ⟨c, hc, _, _, e⟩ := he
  exact ⟨d, hd, e ▸ hc⟩

/-- THEOREM (510.1a): combat damage to a permanent is legal only along a blocking relation
or to the unblocked attacker's own attacked planeswalker/battle -/
theorem obj_damage_where (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (src t n : Nat)
    (h : combatLegal atk blk dfd (src, .obj t, n) = true) :
    blk.contains (t, src) = true ∨ blk.contains (src, t) = true ∨
      (atk.contains src = true ∧ blk.any (·.2 == src) = false ∧ atkObj (dfd src) = some t) := by
  simp only [combatLegal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ((⟨_, h⟩ | h) | ⟨⟨ha, hb⟩, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨ha, hb, ?_⟩)
    simp only [beq_iff_eq] at h
    rcases h with h | h <;> rw [h] <;> rfl

/-- player damage only ever goes to the player that attacker attacks (an attacker on a
planeswalker or battle never hits a player directly) -/
theorem pl_damage_where (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (src p n : Nat)
    (h : combatLegal atk blk dfd (src, .pl p, n) = true) : dfd src = .pl p := by
  simp only [combatLegal, Bool.and_eq_true, beq_iff_eq] at h; exact h.2


/-- THEOREM (310.12a): a battle's protector, once chosen, is a seated opponent of its
controller, named by that controller (310.9a: who = the controller),
the battle is a Siege on the battlefield, and the choice is made only once -/
theorem protect_ok (R ctr cpy dest tgt legal X who b pl) (s : CC) (hn : s.prot b = none)
    (hs : (CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s).prot b = some pl) :
    (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && opposingTeam s.c.ps.s.g p.ctrl pl) = true ∧ pl < R.table.n := by
  simp only [CMove.apply0] at hs
  split at hs
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, h.1.1.2⟩
  · rw [hn] at hs; cases hs

theorem protect_once (R ctr cpy dest tgt legal X who b pl q) (s : CC) (hq : s.prot b = some q) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.protect who b pl) s).prot b = some q := by
  simp only [CMove.apply0]
  split
  · rename_i h; simp [hq] at h
  · exact hq


/-- THEOREM (117.5 + 704.5m/f): after every accepted input, every Aura on the battlefield is
attached to a legal permanent that is on the battlefield, and every creature has toughness > 0 -/
theorem fcAct_board (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    let g := (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g
    (∀ o ∈ (bfView g).bf, o.aura = true → AuraOK (bfView g) o) ∧ (∀ o ∈ (bfView g).bf, o.isCreature = true → 0 < o.tough) :=
  ⟨settled_auras _ (fcAct_settled R ctr cpy dest tgt legal X ap m cc).1,
   settled_tough _ (fcAct_settled R ctr cpy dest tgt legal X ap m cc).1⟩


/-! ## 117.5 across whole games -/

/-- whenever a player can hold priority, no SBA applies and no trigger waits -/
def Settled (s : FC) : Prop :=
  s.cc.c.ps.stepDone = false → Gm.applies s.cc.c.ps.s.g = false ∧ s.cc.c.ps.s.pend = []

theorem fcstep_settled_done (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s) (hd : s.cc.c.ps.stepDone = true) :
    Settled (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), Settled { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } :=
    fun R' tg' m _ => fcAct_settled R' ctr cpy dest tg' legal X s.pos.active m s.cc
  unfold fcstep; dsimp only
  rw [if_pos hd]
  split
  · unfold discStep; split
    · dsimp only
      split
      · intro impossible; contradiction
      · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
    · exact h
  · show (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.stepDone = false →
      Gm.applies (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.s.g = false ∧
      (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.s.pend = []
    generalize ({ s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c } : CS) = c
    intro hd
    by_cases hc : c.ps.stepDone = true
    · simp [settleC, hc] at hd
    · exact settleC_settled R c (by simpa using hc)

/-- item 0 (R32): the generic special-action input on its own (heartbeat limit) -/
theorem fcstep_settled_gsa (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (h : Settled s) (hd : ¬ s.cc.c.ps.stepDone = true) :
    Settled (fcstep R ctr cpy dest tgt legal X a s (.sa pl k)) := by
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
  · exact h

theorem fcCastAct_settled (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result) :
    Gm.applies result.c.ps.s.g = false ∧ result.c.ps.s.pend = [] := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨_, _, rfl⟩
  · exact fcAct_settled R ctr cpy dest tgt legal X ap _ cc
  · exact siegePriorityWindow_ready R.abil R.table.n ap _

theorem fcstep_settled_in (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s) (hd : ¬ s.cc.c.ps.stepDone = true) :
    Settled (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), Settled { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } :=
    fun R' tg' m _ => fcAct_settled R' ctr cpy dest tg' legal X s.pos.active m s.cc
  by_cases hi : ∃ pl k, i = .sa pl k
  · obtain ⟨pl, k, rfl⟩ := hi; exact fcstep_settled_gsa R ctr cpy dest tgt legal X a s pl k h hd
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · split
    · exact h
    · exact fun _ => fcAct_settled _ ctr cpy dest _ legal X s.pos.active _ _
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · rename_i j
    split
    · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
    · exact h
  · split; exact hcm _ _ _; exact h
  · exact h
  · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
  · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
  · split
    · exact h
    · split
      · split
        · split
          · exact h
          · rename_i result success
            exact fun _ => fcCastAct_settled _ ctr cpy dest _ legal X s.pos.active _ _ _ _ _ result success
        · exact h
      · exact h
  · exact hcm _ _ _
  · split
    · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
    · exact h
  · split
    · split
      · exact fun _ => game_window_ready R.abil R.table.n s.pos.active _
      · exact h
    · exact h
  · exfalso; exact hi ⟨_, _, rfl⟩

/-- (R31 split: the step-advance and player-input halves) -/
theorem fcstep_settled (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s) :
    Settled (fcstep R ctr cpy dest tgt legal X a s i) :=
  if hd : s.cc.c.ps.stepDone = true then fcstep_settled_done R ctr cpy dest tgt legal X a s i h hd else fcstep_settled_in R ctr cpy dest tgt legal X a s i h hd

/-- R96: a cast or land play either leaves the state as it was or ends in a settled window -/
theorem fcstep_same_or_settled (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hi : (∃ j md x tg alt adds dv fd, i = .castC j md x tg alt adds dv fd) ∨ ∃ j, i = .land j) :
    fcstep R ctr cpy dest tgt legal X a s i = s ∨ Settled (fcstep R ctr cpy dest tgt legal X a s i) := by
  by_cases hd : s.cc.c.ps.stepDone = true
  · exact Or.inr (fcstep_settled_done R ctr cpy dest tgt legal X a s i (fun h0 => by rw [hd] at h0; cases h0) hd)
  · rcases hi with ⟨j, md, x, tg, alt, adds, dv, fd, rfl⟩ | ⟨j, rfl⟩
    · unfold fcstep; dsimp only
      rw [if_neg hd]
      split
      · exact Or.inl rfl
      · split
        · split
          · split
            · exact Or.inl rfl
            · rename_i result success
              exact Or.inr (fun _ => fcCastAct_settled _ ctr cpy dest _ legal X s.pos.active _ _ _ _ _ result success)
          · exact Or.inl rfl
        · exact Or.inl rfl
    · unfold fcstep; dsimp only
      rw [if_neg hd]
      split
      · exact Or.inr (fun _ => game_window_ready R.abil R.table.n s.pos.active _)
      · exact Or.inl rfl

/-- R96: the loop's step with the choice of characteristics (FaceStep.fcstepF) keeps 117.5 -/
theorem fcstepF_settled (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : Settled s) :
    Settled (fcstepF R ctr cpy dest tgt legal X a s i) := by
  refine fcstepF_or Settled R ctr cpy dest tgt legal X a
    (fun state input settled => fcstep_settled R ctr cpy dest tgt legal X a state input settled) ?_ s i h
  intro state input put _
  cases input <;> simp only [FIn.isPut, Bool.false_eq_true] at put
  · exact fcstep_same_or_settled R ctr cpy dest tgt legal X a state _ (Or.inr ⟨_, rfl⟩)
  · exact fcstep_same_or_settled R ctr cpy dest tgt legal X a state _ (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)

/-- THEOREM (117.5, whole games): in every state of a game run in turn order, whenever a
player can hold priority, no state-based action applies and no triggered ability waits —
so (704.5) no creature with lethal damage or toughness ≤ 0, no illegal Aura, no player at
0 life is ever left standing while someone acts -/
theorem fcrun_settled (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    Settled s → Settled (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => fcrun_settled R ctr cpy dest tgt legal X a is _ (fcstep_settled R ctr cpy dest tgt legal X a s i h)


/-- THEOREM (504.1, 614.11): in the turn flow the draw step's draw is replaced when a draw
replacement applies — the replacement's effect happens instead of the draw -/
theorem draw_step_replaced (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (e : EffI)
    (hp : p.step = .draw) (hs : teamTurns s.g = false) (he : X.drawR s.g p.active = some e) :
    entW0 R X p s = window (wsys R.abil) R.table.n p.active { s with g := e.run s.g } := by
  simp [entW0, hp, drawStepC, drawStepOrder, drawStepSeats, hs, drawC, he]


/-- THEOREM (305.2): once the player has used every land drop they have this turn, another
land input changes nothing (with no extra drops: a second land is refused) -/
theorem extra_land_refused (R ctr cpy dest tgt legal X a) (s : FC) (i : Nat)
    (hd : landsAllowed R s.cc.c.ps.s.g (landActor R s i) ≤ landUses s.cc.c.ps.s.g (landActor R s i)) (hs : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have : mayLandF R s i = false := by simp [mayLandF]; intros; omega
  simp [fcstep, hs, this]

theorem second_land_refused (R ctr cpy dest tgt legal X a) (s : FC) (i : Nat)
    (hx : ∀ n, R.extraLands n = 0) (hp : R.extraP (landActor R s i) = 0) (hd : landUses s.cc.c.ps.s.g (landActor R s i) ≠ 0) (hs : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  apply extra_land_refused R ctr cpy dest tgt legal X a s i _ hs
  have h0 : ∀ l : List GO, (l.map fun o => R.extraLands o.p.name).sum = 0 := by
    intro l; induction l <;> simp_all
  simp only [landsAllowed, h0, hp]; omega

/-- THEOREM (305.1, 116.2a): a land is only played in a main phase, with priority held by the
active player and an empty stack -/
theorem land_when (R : Rules) (s : FC) (i : Nat) (h : mayLandF R s i = true) :
    (s.pos.step = .main1 ∨ s.pos.step = .main2) ∧ activeLandPriority s = true ∧
    s.cc.c.ps.s.stack = [] := by
  simp only [mayLandF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩


/-! ## 104.2a / 104.3: the game ends when at most one player is left in it -/

def inGame (g : Game) (p : Nat) : Bool := (g.pls[p]?).any (fun x => !x.lost)

def alive (n : Nat) (g : Game) : List Nat := (List.range n).filter (inGame g)

/-- 104.2a/104.3g/810.8a (R104, GAPS 373): in a team game, every player still in it is on one team -/
def teamOver (n : Nat) (g : Game) : Bool :=
  g.team.isSome && (match alive n g with | [] => true | q :: r => r.all (fun p => Gm.teamOf g p == Gm.teamOf g q))

/-- 104.4c ends the game on a global draw. Otherwise a multiplayer game
ends when at most one player or one team remains (104.2a, 104.3g). -/
def gameOver (n : Nat) (s : FC) : Bool :=
  EffWinLose.globalDraw s.cc.c.ps.s.g ||
    (decide (2 ≤ n) && (decide ((alive n s.cc.c.ps.s.g).length ≤ 1) || teamOver n s.cc.c.ps.s.g))

/-- Only a departed priority holder forces a pass. A turn whose active
player left can still have priority windows for living players. -/
def out (s : FC) : Bool := !inGame s.cc.c.ps.s.g s.cc.c.ps.holder

/-- the whole flow, stopping when the game is over -/
def gstep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  if gameOver R.table.n s then s
  -- 800.4j: the remaining players can act on a turn whose active player
  -- left. A departed holder cannot make a choice.
  else if out s then fcstep R ctr cpy dest tgt legal X a s (.m .pass)
  else fcstepF R ctr cpy dest tgt legal X a s i   -- R96 (bundle B1): casts and land plays go through the choice of the card's set of characteristics (CR/FaceStep)

/-- 800.4j: a living priority holder retains the ordinary input path
even when the player whose turn it is has left. -/
theorem live_holder_after_departure (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (playing : gameOver R.table.n s = false) (holder : inGame s.cc.c.ps.s.g s.cc.c.ps.holder = true) :
    gstep R ctr cpy dest tgt legal X a s i = fcstepF R ctr cpy dest tgt legal X a s i := by
  simp [gstep, out, playing, holder]

#guard
  let living : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { living with lost := true }
  let card : SB.Perm :=
    { id := 0, name := 1, ctrl := 1, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 2 ^ SB.CT.instant }
  let g : Game := { objs := [{ zone := .hand, owner := 1, p := card }], pls := [lost, living, living], fresh := 1 }
  let ps : PS := { s := { g := g }, active := 0, holder := 1, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{}, {}, {}] } } }
  let rules : Rules :=
    { table := ⟨3, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let after := gstep rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false start (.m (.cast 1 0))
  after.pos.active == 0 && after.cc.c.ps.s.stack == [(1, 0)] && after.cc.c.ps.holder == 1

def grun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (gstep R ctr cpy dest tgt legal X a) s

/-- THEOREM (104.2a): once the game is over nothing changes any more, whatever is input -/
theorem over_final (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    gameOver R.table.n s = true → grun R ctr cpy dest tgt legal X a is s = s
  | [], _, _ => rfl
  | i :: is, s, h => by
    have e : gstep R ctr cpy dest tgt legal X a s i = s := by simp [gstep, h]
    simp only [grun, List.foldl_cons, e]
    exact over_final R ctr cpy dest tgt legal X a is s h

/-- 104.2a: in a finished game with a player left, that player is the only one still in it (the winner) -/
theorem one_winner (n : Nat) (s : FC) (h : gameOver n s = true) (hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false)
    (ht : s.cc.c.ps.s.g.team = none) (p q : Nat)
    (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) : p = q := by
  simp only [gameOver, hd, Bool.false_or, teamOver, ht, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at h
  match hl : alive n s.cc.c.ps.s.g, hp, hq with
  | [x], hp, hq => simp at hp hq; rw [hp, hq]
  | [], hp, _ => cases hp
  | _ :: _ :: _, _, _ => rw [hl] at h; simp at h

/-- 104.2a/104.3g/810.8a (R104): in a finished game, all players still in it are on one team (the winners) -/
theorem one_team (n : Nat) (s : FC) (h : gameOver n s = true) (hd : EffWinLose.globalDraw s.cc.c.ps.s.g = false)
    (p q : Nat)
    (hp : p ∈ alive n s.cc.c.ps.s.g) (hq : q ∈ alive n s.cc.c.ps.s.g) : Gm.teamOf s.cc.c.ps.s.g p = Gm.teamOf s.cc.c.ps.s.g q := by
  simp only [gameOver, hd, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h2 | h2
  · match hl : alive n s.cc.c.ps.s.g, hp, hq with
    | [x], hp, hq => simp at hp hq; rw [hp, hq]
    | [], hp, _ => cases hp
    | _ :: _ :: _, _, _ => rw [hl] at h2; simp at h2
  · simp only [teamOver, Bool.and_eq_true] at h2
    obtain ⟨_, h2⟩ := h2
    revert hp hq h2
    cases alive n s.cc.c.ps.s.g with
    | nil => intro hp; cases hp
    | cons x r =>
      intro hp hq h2; simp only [List.all_eq_true, beq_iff_eq] at h2
      have ex : ∀ y ∈ x :: r, Gm.teamOf s.cc.c.ps.s.g y = Gm.teamOf s.cc.c.ps.s.g x := by
        intro y hy; rcases List.mem_cons.mp hy with rfl | hy
        · rfl
        · exact h2 y hy
      rw [ex p hp, ex q hq]

/-- every whole-game theorem carries over to the stopping flow -/
theorem grun_all (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    FCOK s → FCPrio R.table.n s → Settled s →
      FCOK (grun R ctr cpy dest tgt legal X a is s) ∧ FCPrio R.table.n (grun R ctr cpy dest tgt legal X a is s) ∧
      Settled (grun R ctr cpy dest tgt legal X a is s)
  | [], _, h, hp, hs => ⟨h, hp, hs⟩
  | i :: is, s, h, hp, hs => by
    simp only [grun, List.foldl_cons]
    apply grun_all R ctr cpy dest tgt legal X a is
    all_goals (unfold gstep; split)
    all_goals (try split)
    all_goals first
      | assumption
      | exact fcstep_ok R ctr cpy dest tgt legal X a s _ h
      | exact fcstep_prio R ctr cpy dest tgt legal X a s _ hp
      | exact fcstep_settled R ctr cpy dest tgt legal X a s _ hs
      | exact fcstepF_ok R ctr cpy dest tgt legal X a s _ h
      | exact fcstepF_prio R ctr cpy dest tgt legal X a s _ hp
      | exact fcstepF_settled R ctr cpy dest tgt legal X a s _ hs


/-- THEOREM (800.4a): a player who has left the game has no say: while they hold priority or
it is their turn, every input has exactly the same effect (a pass) -/
theorem out_no_say (R ctr cpy dest tgt legal X a) (s : FC) (i j : FIn) (h : out s = true) :
    gstep R ctr cpy dest tgt legal X a s i = gstep R ctr cpy dest tgt legal X a s j := by
  simp [gstep, h]

/-- 119.4b: choosing to pay no life for Phyrexian symbols is always allowed.
A zero life change cannot match a replacement or prohibition row. -/
theorem phyPaymentOK_zero (g : Game) (pl : Nat) : phyPaymentOK g pl 0 = true := by
  let e : ReplOne.REv := .prim pl (.life pl 0)
  have hrows : ∀ row ∈ ReplGame.rows g, row.applies e = false := by
    intro row hrow
    simp only [ReplGame.rows, ReplGame.derived, List.mem_append,
      ReplGame.stored, List.mem_filterMap] at hrow
    rcases hrow with h | h | h
    · obtain ⟨pos, _, h⟩ := h
      cases hp : ReplGame.parse pos.1 with
      | none => simp [hp] at h
      | some r =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst row
        simp [e, ReplGame.rowRep, ReplGame.pmatchG, ReplGame.pmatch, Gm.nullP]
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp h
      rfl
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp h
      rfl
  have h : ReplGame.replG g e = some e :=
    (ReplGame.idleReplacements g e hrows rfl).1
  simp [phyPaymentOK, phyOK, ReplGame.costProhibited, ReplGame.costEvent, e] at h ⊢
  rw [h]

end CR.GameValidAll
