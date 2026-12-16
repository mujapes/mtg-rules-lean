import CR.GameLeaveAll
set_option linter.deprecated false
/-!
# 800.4a + 704.5a-c: leaving never makes anyone else lose

Closes the GAP noted with `lstep`: "a player who loses in the SBA window that follows the
800.4a purge would only be purged at the next input". That window can never create a new
loser. A player starts losing only through 704.5a-c (life ≤ 0, empty draw, 10 poison),
which read player records only. The input step already ran the window (Settled), so no
remaining player meets them, and the purge and the following SBAs never change a player
record. So the players after `purgeFC` are exactly the players before it.
-/
namespace CR.LeaveNoNewLoser
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- no player record meets a 704.5a-c loss condition (810.8a,c,d: as the SBA check reads it, `plView`) -/
def NoLoser (g : Game) : Prop := ∀ p ∈ plView g, SB.loses p = false
private theorem plView_congr {g g' : Game} (h1 : g'.pls = g.pls) (h2 : g'.team = g.team) (h3 : g'.tshare = g.tshare) (h4 : g'.emp = g.emp) :
    plView g' = plView g := Gm.plView_congr4 h1 h2 h3 h4

private theorem mem_pv {g g' : Game} {p : SB.Pl} (hp : p ∈ plView g') (h1 : g'.pls = g.pls) (h2 : g'.team = g.team)
    (h3 : g'.tshare = g.tshare) (h4 : g'.emp = g.emp) : p ∈ plView g := plView_congr h1 h2 h3 h4 ▸ hp

private theorem tmk_id (g : Game) : ∀ (i : Nat) (ps : List SB.Pl), (∀ p ∈ tvl g i ps, SB.loses p = false) → tmk g i ps = ps
  | _, [], _ => rfl
  | i, p :: ps, h => by
    have h0 := h (tv g i p) (by simp [tvl])
    have h1 := tmk_id g (i+1) ps (fun q hq => h q (by simp [tvl, hq]))
    simp [tmk, h0, h1]

private theorem emk_id (g : Game) : ∀ (i : Nat) (ps : List SB.Pl), (∀ p ∈ evl g i ps, SB.loses p = false) → emk g i ps = ps
  | _, [], _ => rfl
  | i, p :: ps, h => by
    have h0 := h (ev g i p) (by simp [evl])
    have h1 := emk_id g (i+1) ps (fun q hq => h q (by simp [evl, hq]))
    simp [emk, h0, h1]

private theorem step_team (g : Game) : (Gm.step g).team = g.team ∧ (Gm.step g).tshare = g.tshare ∧ (Gm.step g).emp = g.emp := by
  unfold Gm.step; split <;> exact ⟨rfl, rfl, rfl⟩

theorem step_pls (g : Game) (h : NoLoser g) : (Gm.step g).pls = g.pls := by
  unfold Gm.step; split
  · show markPls g = g.pls
    unfold markPls; unfold NoLoser plView at h; split
    · rename_i hs; rw [if_pos hs] at h; exact tmk_id g 0 g.pls h
    · rename_i hs; rw [if_neg hs] at h; split
      · rename_i he; rw [if_pos he] at h; exact emk_id g 0 g.pls h
      · rename_i he; rw [if_neg he] at h
        conv => rhs; rw [← List.map_id g.pls]
        apply List.map_congr_left; intro p hp; simp [h p hp]
  · rfl

theorem wstep_pls (abil) (s : WG) (h : NoLoser s.g) : (wstep abil s).g.pls = s.g.pls := by
  unfold wstep; split
  · exact step_pls s.g h
  · rfl

theorem sbaFix_pls (abil) (s : WG) : NoLoser s.g → (sbaFix (wsys abil).toSBASys s).g.pls = s.g.pls := by
  induction s using sbaFix.induct (W := (wsys abil).toSBASys) with
  | case1 s hap ih =>
    intro h
    rw [sbaFix, dif_pos hap]
    have e : ((wsys abil).toSBASys.sba s).g.pls = s.g.pls := by
      show (wstepL abil s).g.pls = s.g.pls
      unfold wstepL; split
      · exact wstep_pls abil { s with g := lay s.tyOf s.ty s.pt s.g } (fun p hp => h p (by rwa [plView_congr (g := s.g) (g' := lay s.tyOf s.ty s.pt s.g) rfl rfl rfl rfl] at hp))
      · rfl
    have et : ((wsys abil).toSBASys.sba s).g.team = s.g.team ∧ ((wsys abil).toSBASys.sba s).g.tshare = s.g.tshare ∧ ((wsys abil).toSBASys.sba s).g.emp = s.g.emp := by
      show (wstepL abil s).g.team = _ ∧ (wstepL abil s).g.tshare = _ ∧ (wstepL abil s).g.emp = _
      unfold wstepL; split
      · unfold wstep; split <;> first | exact step_team _ | exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    rw [ih (fun p hp => h p (by rwa [plView_congr e et.1 et.2.1 et.2.2] at hp)), e]
  | case2 s hap => intro _; rw [sbaFix, dif_neg hap]

theorem window_pls (abil) (n a : Nat) (s : WG) (h : NoLoser s.g) :
    (window (wsys abil) n a s).g.pls = s.g.pls := by
  unfold window; exact sbaFix_pls abil s h

theorem purgeAll_pls (s : WG) : (purgeAll s).g.pls = s.g.pls := by
  unfold purgeAll
  generalize List.range s.g.pls.length = l
  induction l generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]; split
    · rfl
    · rfl

private theorem purgeAll_team (s : WG) : (purgeAll s).g.team = s.g.team ∧ (purgeAll s).g.tshare = s.g.tshare ∧ (purgeAll s).g.emp = s.g.emp := by
  unfold purgeAll
  generalize List.range s.g.pls.length = l
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [(ih _).1, (ih _).2.1, (ih _).2.2]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem noLoser_of_settled (g : Game) (h : Gm.applies g = false) : NoLoser g := by
  intro p hp
  simp only [Gm.applies, Bool.or_eq_false_iff] at h
  have := h.1.1
  simp only [SB.applies, Bool.or_eq_false_iff, List.any_eq_false] at this
  have h1 := this.1.1 p (by simpa [bfView, bfViewB] using hp)
  simpa using h1

/-- THEOREM: the 800.4a purge and the SBA/trigger window after it leave every player record
unchanged; in particular nobody starts losing there -/
theorem purgeFC_pls (R : Rules) (s : FC) (hs : s.cc.c.ps.stepDone = false → NoLoser s.cc.c.ps.s.g) :
    (purgeFC R s).cc.c.ps.s.g.pls = s.cc.c.ps.s.g.pls := by
  show (settleC R (pcs s)).ps.s.g.pls = s.cc.c.ps.s.g.pls
  unfold settleC
  by_cases hd : s.cc.c.ps.stepDone = true
  · rw [if_pos (by simpa [pcs] using hd)]; exact purgeAll_pls _
  · rw [if_neg (by simpa [pcs] using hd)]
    have hn := hs (by simpa using hd)
    show (window (wsys R.abil) _ _ (syncSiegePending (pcs s).ps.s)).g.pls = _
    have view : plView (pcs s).ps.s.g = plView s.cc.c.ps.s.g :=
      plView_congr (purgeAll_pls _) (purgeAll_team _).1 (purgeAll_team _).2.1 (purgeAll_team _).2.2
    rw [window_pls R.abil R.table.n (pcs s).ps.active (syncSiegePending (pcs s).ps.s) (fun p hp =>
      hn p (view ▸ mem_pv (g := (pcs s).ps.s.g) hp rfl rfl rfl rfl))]
    exact purgeAll_pls _

/-- the announce rounds after a settled state leave every player record unchanged -/
theorem annFC_pls (R ctr cpy dest tgt legal X) (s : FC) (hs : Settled s) :
    (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s.g.pls = s.cc.c.ps.s.g.pls := by
  unfold annFC; split
  · rfl
  · rename_i hd
    exact (annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => Gm.applies cc.c.ps.s.g = false ∧ cc.c.ps.s.g.pls = s.cc.c.ps.s.g.pls)
      (fun cc hc => ⟨(game_window_ready (rulesC s R).abil R.table.n s.pos.active _).1,
        (window_pls (rulesC s R).abil R.table.n s.pos.active
          (syncSiegePending (trigC (rulesC s R).abil (rulesC s R).tmore (rulesC s R).tonce cc.c.ps.s.g
            (annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst cc))).c.ps.s)
          (fun p hp => noLoser_of_settled _ hc.1 p (mem_pv hp rfl rfl rfl rfl))).trans hc.2⟩)
      annFuel s.cc ⟨(hs (by simpa using hd)).1, rfl⟩).2

/-- THEOREM: within one input of the full game (one the 310.9a protector gate and the 608.2g free-cast window let through), every player who has lost by the end of it
had already lost before the 800.4a purge ran, so the purge took all their things with them -/
theorem lstep_losers (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) (hg : gameOver R.table.n s = false)
    (hn : (needProt s && !i.isProt) = false) (hw : (waitF s && !i.freeIn s.cc.c.ps.s.g) = false) :
    (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.pls =
      (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.pls := by
  have g := grun_all R ctr cpy dest tgt legal X a [i] s h hp hs
  simp only [grun, List.foldl_cons, List.foldl_nil] at g
  simp only [lstep, hg, hn, hw, Bool.false_or, Bool.false_eq_true, if_false]
  have g' := dnFC_all _ X _ g.1 g.2.1
  have r := purgeFC_all R _ g'.1 g'.2
  exact (annFC_pls R ctr cpy dest tgt legal X _ r.2.2).trans (purgeFC_pls R _ (fun hd p hp => noLoser_of_settled _ (g.2.2 hd).1 p (mem_pv hp rfl rfl rfl rfl)))

end CR.LeaveNoNewLoser
