import CR.PTGame
/-!
# 613 + 117.5: whenever a player can hold priority, the stored board is the layered one

Recomputing P/T on the stored board (Gm.setPT with the state's own rule) changes nothing in
every reachable state where a player may act; with 117.5 it follows that no SBA applies to
the recomputed board either.
-/
namespace CR.PTSettled
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- whenever a player can hold priority, the board already carries its layered P/T -/
def BoardL (s : FC) : Prop :=
  s.cc.c.ps.stepDone = false → Gm.setPT s.cc.c.ps.s.pt s.cc.c.ps.s.g = s.cc.c.ps.s.g

theorem fcAct_boardL (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    Gm.setPT (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.pt (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g =
      (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g :=
  CR.PTGame.window_board_layered R.abil R.table.n ap _

theorem settleC_boardL (R : Rules) (c : CS) (hd : c.ps.stepDone = false) :
    Gm.setPT (settleC R c).ps.s.pt (settleC R c).ps.s.g = (settleC R c).ps.s.g := by
  unfold settleC; rw [if_neg (by simp [hd])]
  exact CR.PTGame.window_board_layered R.abil R.table.n c.ps.active _

theorem fcstep_boardL_done (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : BoardL s) (hd : s.cc.c.ps.stepDone = true) :
    BoardL (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), BoardL { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } :=
    fun R' tg' m _ => fcAct_boardL R' ctr cpy dest tg' legal X s.pos.active m s.cc
  unfold fcstep; dsimp only
  rw [if_pos hd]
  split
  · unfold discStep; split
    · dsimp only
      split
      · intro impossible; contradiction
      · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
    · exact h
  · show (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.stepDone = false →
      Gm.setPT (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.s.pt
        (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.s.g =
      (settleC R { s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c }).ps.s.g
    generalize ({ s.cc.c with ps := (advStepX R (skipX R s X) a (fsOf s)).ps, pools := emptyPoolsK (keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c) s.cc.c.pools, fireK := keepKOnAdvance s.pos.step (advStepX R (skipX R s X) a (fsOf s)).pos.step s.cc.c } : CS) = c
    intro hd
    by_cases hc : c.ps.stepDone = true
    · simp [settleC, hc] at hd
    · exact settleC_boardL R c (by simpa using hc)

/-- R31: the special-action input on its own (keeps fcstep_boardL_in under the heartbeat limit) -/
theorem fcstep_boardL_sa (R ctr cpy dest tgt legal X a) (s : FC) (pl j k : Nat) (h : BoardL s) (hd : ¬ s.cc.c.ps.stepDone = true) :
    BoardL (fcstep R ctr cpy dest tgt legal X a s (.exileSA pl j k)) := by
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · split
    · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
    · exact h
  · exact h

/-- item 0 (R32): the generic special-action input on its own (heartbeat limit) -/
theorem fcstep_boardL_gsa (R ctr cpy dest tgt legal X a) (s : FC) (pl k : Nat) (h : BoardL s) (hd : ¬ s.cc.c.ps.stepDone = true) :
    BoardL (fcstep R ctr cpy dest tgt legal X a s (.sa pl k)) := by
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
  · exact h

theorem fcCastAct_boardL (R ctr cpy dest tgt legal X ap pl card required choice cc result)
    (success : fcCastAct R ctr cpy dest tgt legal X ap pl card required choice cc = some result) :
    result.c.ps.stepDone = false → Gm.setPT result.c.ps.s.pt result.c.ps.s.g = result.c.ps.s.g := by
  rcases fcCastAct_cases R ctr cpy dest tgt legal X ap pl card required choice cc result success with
    rfl | ⟨_, _, rfl⟩
  · exact fun _ => fcAct_boardL R ctr cpy dest tgt legal X ap _ cc
  · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n ap _

theorem fcstep_boardL_in (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : BoardL s) (hd : ¬ s.cc.c.ps.stepDone = true) :
    BoardL (fcstep R ctr cpy dest tgt legal X a s i) := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), BoardL { s with cc := fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc } :=
    fun R' tg' m _ => fcAct_boardL R' ctr cpy dest tg' legal X s.pos.active m s.cc
  by_cases hg : ∃ pl k, i = .sa pl k
  · obtain ⟨pl, k, rfl⟩ := hg; exact fcstep_boardL_gsa R ctr cpy dest tgt legal X a s pl k h hd
  by_cases hi : ∃ pl j k, i = .exileSA pl j k
  · obtain ⟨pl, j, k, rfl⟩ := hi; exact fcstep_boardL_sa R ctr cpy dest tgt legal X a s pl j k h hd
  unfold fcstep; dsimp only
  rw [if_neg hd]
  split
  · split
    · exact h
    · exact fun _ => fcAct_boardL _ ctr cpy dest _ legal X s.pos.active _ _
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · split; exact hcm _ _ _; exact h
  · rename_i j
    split
    · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
    · exact h
  · split; exact hcm _ _ _; exact h
  · exact h
  · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
  · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
  · split
    · exact h
    · split
      · split
        · split
          · exact h
          · rename_i result success
            exact fcCastAct_boardL _ ctr cpy dest _ legal X s.pos.active _ _ _ _ _ result success
        · exact h
      · exact h
  · exact hcm _ _ _
  · split
    · exact fun _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _
    · exact h
  · exfalso; exact hi ⟨_, _, _, rfl⟩
  · exfalso; exact hg ⟨_, _, rfl⟩
/-- (R31 split: the step-advance and player-input halves) -/
theorem fcstep_boardL (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : BoardL s) :
    BoardL (fcstep R ctr cpy dest tgt legal X a s i) :=
  if hd : s.cc.c.ps.stepDone = true then fcstep_boardL_done R ctr cpy dest tgt legal X a s i h hd else fcstep_boardL_in R ctr cpy dest tgt legal X a s i h hd

theorem fcrun_boardL (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    BoardL s → BoardL (fcrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => fcrun_boardL R ctr cpy dest tgt legal X a is _ (fcstep_boardL R ctr cpy dest tgt legal X a s i h)

theorem gstep_boardL (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : BoardL s) :
    BoardL (gstep R ctr cpy dest tgt legal X a s i) := by
  unfold gstep; split
  · exact h
  · split
    · exact fcstep_boardL R ctr cpy dest tgt legal X a s _ h
    · exact fcstepF_or BoardL R ctr cpy dest tgt legal X a (fun s i h => fcstep_boardL R ctr cpy dest tgt legal X a s i h) (fun s i hi hd => fcstep_put_or R ctr cpy dest tgt legal X a s i (fun cc => cc.c.ps.stepDone = false → Gm.setPT cc.c.ps.s.pt cc.c.ps.s.g = cc.c.ps.s.g) (fun R' tg' pl card required choice cc result success => fcCastAct_boardL R' ctr cpy dest tg' legal X s.pos.active pl card required choice cc result success) (fun cc _ => CR.PTGame.window_board_layered R.abil R.table.n s.pos.active _) hi hd) s i h   -- R96

theorem grun_boardL (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    BoardL s → BoardL (grun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => by
    simp only [grun, List.foldl_cons]
    exact grun_boardL R ctr cpy dest tgt legal X a is _ (gstep_boardL R ctr cpy dest tgt legal X a s i h)

theorem purgeFC_boardL (R : Rules) (s : FC) : BoardL (purgeFC R s) := by
  intro hd
  change (settleC R (pcs s)).ps.stepDone = false at hd
  change Gm.setPT (settleC R (pcs s)).ps.s.pt (settleC R (pcs s)).ps.s.g = (settleC R (pcs s)).ps.s.g
  generalize pcs s = c at hd ⊢
  by_cases hc : c.ps.stepDone = true
  · simp [settleC, hc] at hd
  · exact settleC_boardL R c (by simpa using hc)

theorem annFC_boardL (R ctr cpy dest tgt legal X) (s : FC) (h : BoardL s) :
    BoardL (annFC R ctr cpy dest tgt legal X s) := by
  unfold annFC; split
  · exact h
  · rename_i hd
    intro _
    exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => Gm.setPT cc.c.ps.s.pt cc.c.ps.s.g = cc.c.ps.s.g)
      (fun cc _ => CR.PTGame.window_board_layered _ _ _ _)
      annFuel s.cc (h (by simpa using hd))

theorem lstep_boardL (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (h : BoardL s) :
    BoardL (lstep R ctr cpy dest tgt legal X a s i) := by
  unfold lstep; split
  · exact h
  · split
    · exact annFC_boardL R ctr cpy dest tgt legal X _ (purgeFC_boardL R _)
    · exact annFC_boardL R ctr cpy dest tgt legal X _ (purgeFC_boardL R _)

theorem lrun_boardL (R ctr cpy dest tgt legal X a) : ∀ (is : List FIn) (s : FC),
    BoardL s → BoardL (lrun R ctr cpy dest tgt legal X a is s)
  | [], _, h => h
  | i :: is, s, h => by
    simp only [lrun, List.foldl_cons]
    exact lrun_boardL R ctr cpy dest tgt legal X a is _ (lstep_boardL R ctr cpy dest tgt legal X a s i h)

/-- THEOREM (117.5 under 613): in every state of a whole game (players leaving included) in
which a player can hold priority, no SBA applies to the RECOMPUTED (layered) board -/
theorem lrun_settled_layered (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) (hb : BoardL s)
    (hd : (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.stepDone = false) :
    Gm.applies (Gm.setPT (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.pt
      (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g) = false := by
  rw [lrun_boardL R ctr cpy dest tgt legal X a is s hb hd]
  exact ((lrun_all R ctr cpy dest tgt legal X a is s h hp hs).2.2 hd).1

end CR.PTSettled
