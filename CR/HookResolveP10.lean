import CR.HookResolveP9
set_option linter.deprecated false
/-!
# R69 (GAPS 340 hole 1): the sneak attacker stays in CC.atk to the next loop state

Frame lemmas for CC.atk along every wrapper of lstep after the pass move: prune keeps an attacker
that is still on the battlefield (506.4 removes it otherwise), absorb only adds (508.4), the 117.5
check move (fcRound) and each 603.3d announce round (fcAgain, annLoop, annFC) keep it, dnFC (702.145)
and purgeFC (SBA window) keep it. No step advance on this path (stepDone false: the cleanup move,
which empties atk, is not run). Hypotheses: the attacker is on the battlefield after each wrapper
(onBfId; it is not removed by an SBA, a day/night transform or a control change: these are the
legitimate 506.4 removals).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

theorem prune_keep (s : CC) (a : Nat) (h : a ∈ s.atk) (hb : onBfId s.c.ps.s.g a = true) :
    a ∈ (prune s).atk := by
  simp only [prune, List.mem_filter]; exact ⟨h, hb⟩

theorem absorb_keep (s : CC) (a : Nat) (h : a ∈ s.atk) : a ∈ (absorb s).atk := by
  simp only [absorb, absorbB, absorbA, List.mem_append]; exact Or.inl h

abbrev RoundNoRegeneration (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (X : RCtx) (ap : Nat) (pre cc : CC) (a : Nat) : Prop :=
  regeneratedSince (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s.g
    (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.g a = false

abbrev AgainNoRegeneration (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (X : RCtx) (ap : Nat) (cc : CC) (a : Nat) : Prop :=
  RoundNoRegeneration R ctr cpy dest tgt legal X ap cc (annW tgt legal (tchPrune R.trinst cc)) a

/-- 117.5: checking keeps an attacker that is still on the battlefield and
did not regenerate during the check. -/
theorem check_keep (R ctr cpy dest tgt legal X n ap) (s : CC) (a : Nat) (h : a ∈ s.atk)
    (hb : onBfId ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X s).c.ps.s.g a = true)
    (hr : regeneratedSince s.c.ps.s.g ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X s).c.ps.s.g a = false) :
    a ∈ ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X s).atk := by
  unfold CMove.apply at hb ⊢
  refine prune_keep (pruneRegenerated s _) a ?_ hb
  apply (pruneRegenerated_attacker _ _ _).mpr
  exact ⟨absorb_keep _ a (by simpa [keepPriorAttackers, logC, CMove.apply0, isChk, pruneChangedCreatureControllers, retireWalkerControlTargets] using h), hr⟩

theorem fcRound_keep (R ctr cpy dest tgt legal X ap) (pre cc : CC) (a : Nat) (h : a ∈ cc.atk)
    (hb : onBfId (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.g a = true)
    (hr : RoundNoRegeneration R ctr cpy dest tgt legal X ap pre cc a) :
    a ∈ (fcRound R ctr cpy dest tgt legal X ap pre cc).atk :=
  check_keep _ _ _ _ _ _ _ _ _ _ a (by simpa [trigC] using h) hb hr

theorem fcAgain_keep (R ctr cpy dest tgt legal X ap) (cc : CC) (a : Nat) (h : a ∈ cc.atk)
    (hb : onBfId (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.g a = true)
    (hr : AgainNoRegeneration R ctr cpy dest tgt legal X ap cc a) :
    a ∈ (fcAgain R ctr cpy dest tgt legal X ap cc).atk :=
  fcRound_keep _ _ _ _ _ _ _ _ _ _ a (by simpa [annW, withEvs, tchPrune] using h) hb hr

-- SUSPECT (R76, ∀-state hr, unsat not proved): superseded by HookResolveP13.annLoop_atkR
theorem annLoop_keep (R ctr cpy dest tgt legal X ap) (a : Nat)
    (hr : ∀ cc : CC, a ∈ cc.atk → onBfId (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.g a = true ∧
      AgainNoRegeneration R ctr cpy dest tgt legal X ap cc a) :
    ∀ (k : Nat) (cc : CC), a ∈ cc.atk → a ∈ (annLoop R ctr cpy dest tgt legal X ap k cc).atk
  | 0, _, h => h
  | k + 1, cc, h => by
    unfold annLoop; split
    · exact h
    · exact annLoop_keep R ctr cpy dest tgt legal X ap a hr k _ (fcAgain_keep _ _ _ _ _ _ _ _ cc a h (hr cc h).1 (hr cc h).2)

-- SUSPECT (R76, ∀-state hr, unsat not proved): superseded by HookResolveP13.annFC_atkR
theorem annFC_keep (R ctr cpy dest tgt legal X) (s : FC) (a : Nat) (h : a ∈ s.cc.atk)
    (hr : ∀ cc : CC, a ∈ cc.atk → onBfId (fcAgain (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active cc).c.ps.s.g a = true ∧
      AgainNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active cc a) :
    a ∈ (annFC R ctr cpy dest tgt legal X s).cc.atk := by
  unfold annFC; split
  · exact h
  · exact annLoop_keep _ _ _ _ _ _ _ _ a hr _ _ h

theorem dnFC_keep (X : RCtx) (s : FC) (a : Nat) (h : a ∈ s.cc.atk)
    (hb : onBfId (dnFC X s).cc.c.ps.s.g a = true) : a ∈ (dnFC X s).cc.atk :=
  prune_keep _ a h hb

theorem purgeFC_keep (R : Rules) (s : FC) (a : Nat) (h : a ∈ s.cc.atk)
    (hb : onBfId (purgeFC R s).cc.c.ps.s.g a = true)
    (control : purgeKeepsController R s a = true) : a ∈ (purgeFC R s).cc.atk :=
  purge_keeps_attacker_before_type_check R s a h control hb

/-- the move inside fcAct, then its trigger round and one announce round (117.5) -/
-- SUSPECT (R76, ∀-state hb1/hb2, unsat not proved): superseded by HookResolveP13.fcAct_atkR
theorem fcAct_keep (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (a : Nat)
    (h : a ∈ (capply R ctr cpy dest tgt legal X m cc).atk)
    (hb1 : ∀ c : CC, a ∈ c.atk → onBfId (fcRound R ctr cpy dest tgt legal X ap cc c).c.ps.s.g a = true ∧
      RoundNoRegeneration R ctr cpy dest tgt legal X ap cc c a)
    (hb2 : ∀ c : CC, a ∈ c.atk → onBfId (fcAgain R ctr cpy dest tgt legal X ap c).c.ps.s.g a = true ∧
      AgainNoRegeneration R ctr cpy dest tgt legal X ap c a) :
    a ∈ (fcAct R ctr cpy dest tgt legal X ap m cc).atk := by
  unfold fcAct fcAfterMove
  have h1 : a ∈ (annW tgt legal (tchPrune R.trinst (withEvs (capply R ctr cpy dest tgt legal X m cc)
      (moveEvents tgt m cc (capply R ctr cpy dest tgt legal X m cc))))).atk := by
    simpa [annW, withEvs, tchPrune] using h
  have h2 := fcRound_keep _ _ _ _ _ _ _ _ _ _ a h1 (hb1 _ h1).1 (hb1 _ h1).2
  exact fcAgain_keep _ _ _ _ _ _ _ _ _ a h2 (hb2 _ h2).1 (hb2 _ h2).2

/-- the loop's pass (or the forced pass of a player who left, 800.4a): gstep's combat state is fcAct's -/
theorem gstep_pass_cc (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hi : out s = true ∨ i = .m .pass none)
    (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false) :
    (gstep R ctr cpy dest tgt legal X a s i).cc = fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X
      s.pos.active (.t (.base .pass)) (preAct s (actTg (tgtC s tgt) none) .pass).cc := by
  have e : (fcstep R ctr cpy dest tgt legal X a s (.m .pass none)).cc = fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X
      s.pos.active (.t (.base .pass)) (preAct s (actTg (tgtC s tgt) none) .pass).cc := by
    unfold fcstep; rw [if_neg (by simp [hd])]; dsimp only; rw [if_neg (by simp [hb])]
  unfold gstep; rw [if_neg (by simp [hg])]
  by_cases ho : out s = true
  · rw [if_pos ho]; exact e
  · rw [if_neg ho]; rcases hi with hi | hi
    · exact absurd hi ho
    · subst hi; exact e

/-- THEOREM (506.4 frame + 508.4): an attacker of the loop's pass move (CC.atk) is still attacking
in the next loop state, given it is on the battlefield after each wrapper of the same lstep -/
-- SUSPECT (R76, ∀-state hb1/hb2/han, unsat not proved): superseded by HookResolveP13.lstep_atk_keyR
theorem lstep_atk_keep (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (F : Nat)
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hM : F ∈ (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc).atk)
    (hb1 : ∀ c : CC, F ∈ c.atk → onBfId (fcRound (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (preAct s (actTg (tgtC s tgt) none) .pass).cc c).c.ps.s.g F = true ∧
      RoundNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
        (preAct s (actTg (tgtC s tgt) none) .pass).cc c F)
    (hb2 : ∀ c : CC, F ∈ c.atk → onBfId (fcAgain (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c).c.ps.s.g F = true ∧
      AgainNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c F)
    (hdn : onBfId (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g F = true)
    (hpu : onBfId (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc.c.ps.s.g F = true ∧
      purgeKeepsController R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)) F = true)
    (han : ∀ c : CC, F ∈ c.atk → onBfId (fcAgain (rulesC (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))) R)
      ctr cpy dest (tgtC (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))) tgt) legal X
      (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).pos.active c).c.ps.s.g F = true ∧
      let final := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      AgainNoRegeneration (rulesC final R) ctr cpy dest (tgtC final tgt) legal X final.pos.active c F) :
    F ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.atk := by
  have h0 : F ∈ (gstep R ctr cpy dest tgt legal X a s i).cc.atk := by
    rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
    exact fcAct_keep _ _ _ _ _ _ _ _ _ _ F hM hb1 hb2
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  exact annFC_keep _ _ _ _ _ _ _ _ F (purgeFC_keep _ _ F (dnFC_keep _ _ F h0 hdn) hpu.1 hpu.2) han

/-- THEOREM (702.190b + 508.4 + 506.4 frame on lstep): the pass resolving an untargeted sneak-paid
permanent spell; in the next loop state the new permanent F is on the battlefield tapped AND
attacking (CC.atk), its 508.4 row (F, k, n) written by the pass move. Hyps as lstep_sneak, plus:
the row is not yet absorbed and passes joinOK, and F is on the battlefield after each wrapper. -/
-- SUSPECT (R76, ∀-state hb1/hb2/han, unsat not proved): superseded by HookResolveP13.run_sneak_attackingR
theorem lstep_sneak_attacking (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn) (x rest) (o : GO) (k n : Nat)
    (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (htb : tbl = tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hn : ¬ passesAfterInput R.table.n (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps <
      passLimit R.table.n (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s.g)
    (hs : (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s.stack = x :: rest) (hx : isSpell x = true)
    (ht : tgtC s tgt x = []) (hdx : dest x.1 = .battlefield)
    (hprep : (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s.g.ext entersPreparedTag = [])
    (h11 : ((sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g, r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.objs.find?
      (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g o.p.id o.p.name = true)
    (hT : KwSneak.sneakTgt (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g o.p.id = some (k, n))
    (hsafe : ∀ t, ∀ y ∈ (wb t).objs, y.p.id = (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.fresh →
      y.zone = .battlefield → SB.dies (bfView (wb t)) y.p = false)
    (hdn : ∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.fresh →
      let G := gstep R ctr cpy dest tgt legal X a s i
      q.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : ∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false)
    (hA : ∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.fresh →
      let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK q cc.c.ps.s (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s)
    (F : Nat) (hF : F = (sxoRun (effCC tbl x { (preAct s (actTg (tgtC s tgt) none) .pass).cc.c.ps.s with stack := rest })).g.fresh)
    (hjd : (F, k, n) ∈ (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc).c.ps.s.g.joinAtk.drop (preAct s (actTg (tgtC s tgt) none) .pass).cc.joined)
    (hjo : joinOK (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc).c.ps.s.g (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc).c.ps.active (F, k, n) 0
      (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
        (preAct s (actTg (tgtC s tgt) none) .pass).cc).prot = true)
    (hjr : let c := (preAct s (actTg (tgtC s tgt) none) .pass).cc
           let move := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c
           regeneratedSince c.c.ps.s.g move.c.ps.s.g F = false)
    (hb1 : ∀ c : CC, F ∈ c.atk → onBfId (fcRound (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (preAct s (actTg (tgtC s tgt) none) .pass).cc c).c.ps.s.g F = true ∧
      RoundNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
        (preAct s (actTg (tgtC s tgt) none) .pass).cc c F)
    (hb2 : ∀ c : CC, F ∈ c.atk → onBfId (fcAgain (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c).c.ps.s.g F = true ∧
      AgainNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c F)
    (hbd : onBfId (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g F = true)
    (hpu : onBfId (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc.c.ps.s.g F = true ∧
      purgeKeepsController R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)) F = true)
    (han : ∀ c : CC, F ∈ c.atk → onBfId (fcAgain (rulesC (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))) R)
      ctr cpy dest (tgtC (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))) tgt) legal X
      (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).pos.active c).c.ps.s.g F = true ∧
      let final := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      AgainNoRegeneration (rulesC final R) ctr cpy dest (tgtC final tgt) legal X final.pos.active c F) :
    (∃ y ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs,
      y.zone = .battlefield ∧ y.p.id = F ∧ y.p.tapped = true) ∧
    F ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.atk := by
  subst hF
  obtain ⟨h1, _, h3⟩ := lstep_sneak R ctr cpy dest tgt legal X a s i _ rfl x rest o k n tbl htb hg hpr hw hi hd hb
    hn hs hx ht hdx hprep h11 hr hf hp hT hsafe hdn hl hA
  exact ⟨h1, lstep_atk_keep R ctr cpy dest tgt legal X a s i _ hg hpr hw hi hd hb (h3 hjd hjo hjr) hb1 hb2 hbd hpu han⟩

end CR.HookResolve
