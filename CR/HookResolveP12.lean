import CR.HookResolveP11
set_option linter.deprecated false
/-!
# R72 (GAPS 340 hole 1): per-round key lemmas with the attacker in CC.atk

The onBfId hypotheses hb1 / hb2 / han of lstep_atk_keep quantified over an arbitrary
intermediate CC. Here they are replaced by an invariant carried through every round:
"F = k.1 is in CC.atk AND the battlefield record k is present". Each round (trigger step,
117.5 check, announce round, the announce loop) keeps the record (no SBA kills it: hsafe)
and hence (506.4: still a creature on the battlefield) keeps F attacking.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll
open CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP8 CR.KwEntHook

/-- 506.4 bridge, record form: the key record itself is a creature -/
theorem onBfId_of_keyC (g : Game) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hc : ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (h : ∃ o ∈ g.objs, keyOf o = k) : onBfId g k.1 = true := by
  obtain ⟨o, ho, hk⟩ := h
  have hid : o.p.id = k.1 := by rw [← hk]; rfl
  have hzo : o.zone = .battlefield := by rw [← hz, ← hk]; rfl
  unfold onBfId
  rw [List.any_eq_true]
  exact ⟨o, ho, by simp [hid, onBf, hzo, (hc o ho hk).1, (hc o ho hk).2]⟩

/-- 603.3d + 117.5: one trigger-and-check round keeps a battlefield record no SBA kills -/
-- VACUOUS (R74, hsafe_univ_false): superseded by fcRound_keyR
theorem fcRound_keyK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (pre c : CC) : KeyK k c.c.ps.s (fcRound R ctr cpy dest tgt legal X ap pre c).c.ps.s := by
  intro h; unfold fcRound
  exact check_keyK R ctr cpy dest tgt legal X ap k hz (fun _ => True) (fun _ _ => trivial)
    (fun t _ => hsafe t) _ trivial (trigC_keyK R k _ c h)

/-- one announce round keeps it -/
-- VACUOUS (R74, hsafe_univ_false): superseded by fcAgain_keyR
theorem fcAgain_keyK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (c : CC) : KeyK k c.c.ps.s (fcAgain R ctr cpy dest tgt legal X ap c).c.ps.s := by
  intro h; unfold fcAgain
  exact fcRound_keyK R ctr cpy dest tgt legal X ap k hz hsafe _ _
    (by simpa only [annW, tchPrune, withEvs, setGame] using h)

/-- the combined invariant: attacker k.1 in CC.atk and its record present -/
def AtkK (k : Nat × Zone × Bool × Nat × List Nat) (c : CC) : Prop :=
  k.1 ∈ c.atk ∧ ∃ o ∈ c.c.ps.s.g.objs, keyOf o = k

/-- THEOREM (per-round key lemma, 506.4 + 704 + 603.3d): a trigger-and-check round keeps AtkK -/
-- VACUOUS (R74, hsafe_univ_false): superseded by fcRound_atkR
theorem fcRound_atkK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (pre c : CC) (hr : RoundNoRegeneration R ctr cpy dest tgt legal X ap pre c k.1) (h : AtkK k c) : AtkK k (fcRound R ctr cpy dest tgt legal X ap pre c) := by
  have hk := fcRound_keyK R ctr cpy dest tgt legal X ap k hz hsafe pre c h.2
  exact ⟨fcRound_keep _ _ _ _ _ _ _ _ _ _ _ h.1 (onBfId_of_keyC _ k hz (hcr _) hk) hr, hk⟩

-- VACUOUS (R74, hsafe_univ_false): superseded by fcAgain_atkR
theorem fcAgain_atkK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (c : CC) (hr : AgainNoRegeneration R ctr cpy dest tgt legal X ap c k.1) (h : AtkK k c) : AtkK k (fcAgain R ctr cpy dest tgt legal X ap c) := by
  have hk := fcAgain_keyK R ctr cpy dest tgt legal X ap k hz hsafe c h.2
  exact ⟨fcAgain_keep _ _ _ _ _ _ _ _ _ _ h.1 (onBfId_of_keyC _ k hz (hcr _) hk) hr, hk⟩

/-- the announce loop keeps AtkK -/
-- VACUOUS (R74, hsafe_univ_false): superseded by annLoop_atkR
theorem annLoop_atkK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ∀ c, AgainNoRegeneration R ctr cpy dest tgt legal X ap c k.1) :
    ∀ (n : Nat) (cc : CC), AtkK k cc → AtkK k (annLoop R ctr cpy dest tgt legal X ap n cc)
  | 0, _, h => h
  | n + 1, cc, h => by
    unfold annLoop; split
    · exact h
    · exact annLoop_atkK R ctr cpy dest tgt legal X ap k hz hsafe hcr hr n _
        (fcAgain_atkK _ _ _ _ _ _ _ _ k hz hsafe hcr cc (hr cc) h)

-- VACUOUS (R74, hsafe_univ_false): superseded by annFC_atkR
theorem annFC_atkK (R ctr cpy dest tgt legal X) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ∀ c, AgainNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c k.1)
    (h : AtkK k s.cc) : AtkK k (annFC R ctr cpy dest tgt legal X s).cc := by
  unfold annFC; split
  · exact h
  · exact annLoop_atkK _ _ _ _ _ _ _ _ k hz hsafe hcr hr _ _ h

/-- one accepted input: AtkK right after the move survives fcAct's rounds -/
-- VACUOUS (R74, hsafe_univ_false): superseded by fcAct_atkR
theorem fcAct_atkK (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ∀ before after, RoundNoRegeneration R ctr cpy dest tgt legal X ap before after k.1)
    (h : AtkK k (capply R ctr cpy dest tgt legal X m cc)) :
    AtkK k (fcAct R ctr cpy dest tgt legal X ap m cc) := by
  unfold fcAct fcAfterMove
  refine fcAgain_atkK _ _ _ _ _ _ _ _ k hz hsafe hcr _ (hr _ _) (fcRound_atkK _ _ _ _ _ _ _ _ k hz hsafe hcr _ _ (hr _ _) ⟨?_, ?_⟩)
  · simpa [annW, withEvs, tchPrune] using h.1
  · simpa only [annW, tchPrune, withEvs, setGame] using h.2

/-- THEOREM (GAPS 340 hole 1: 506.4 frame + 508.4 + 704 on lstep, no per-state onBfId hyps):
an attacker of the loop's pass move whose battlefield record k no SBA kills, that day/night does
not transform and that stays a creature, is still attacking (and its record present) in the
next loop state. Discharges hb1 / hb2 / hdn / hpu / han of lstep_atk_keep. -/
-- VACUOUS (R74, hsafe_univ_false): superseded by lstep_atk_keyR
theorem lstep_atk_keyK (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hM : AtkK k (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc))
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hrMove : ∀ pre c, RoundNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active pre c k.1)
    (hrAnn : let final := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
             ∀ c, AgainNoRegeneration (rulesC final R) ctr cpy dest (tgtC final tgt) legal X final.pos.active c k.1)
    (hdn : let G := gstep R ctr cpy dest tgt legal X a s i
      k.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : (∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false) ∧
      purgeKeepsController R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)) k.1 = true) :
    AtkK k (lstep R ctr cpy dest tgt legal X a s i).cc := by
  have h0 : AtkK k (gstep R ctr cpy dest tgt legal X a s i).cc := by
    rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
    exact fcAct_atkK _ _ _ _ _ _ _ _ _ _ k hz hsafe hcr hrMove hM
  have k1 := dnFC_key X _ k hdn h0.2
  have h1 : AtkK k (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc :=
    ⟨dnFC_keep _ _ _ h0.1 (onBfId_of_keyC _ k hz (hcr _) k1), k1⟩
  have k2 := purgeFC_key R _ k hz hl.1 (fun _ => True) (fun _ => trivial) (fun _ _ => trivial)
    (fun t _ => hsafe t) h1.2
  have h2 : AtkK k (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc :=
    ⟨purgeFC_keep _ _ _ h1.1 (onBfId_of_keyC _ k hz (hcr _) k2) hl.2, k2⟩
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  exact annFC_atkK _ _ _ _ _ _ _ _ k hz hsafe hcr hrAnn h2

/-! ## CC.dfd frame: the defender recorded for an attacker is never rewritten while it stays in atk -/

theorem prune_dfd (s : CC) : (prune s).dfd = s.dfd := rfl

/-- 508.4: absorb only records defenders for NEW joiners (not already in atk) -/
theorem absorb_dfd (s : CC) (a : Nat) (h : a ∈ s.atk) : (absorb s).dfd a = s.dfd a := by
  simp only [absorb, absorbB, absorbA]
  rw [List.find?_eq_none.mpr]
  intro e he
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at he
  simp only [beq_iff_eq]
  intro hea; subst hea
  have : s.atk.contains e.1 = true := List.elem_eq_true_of_mem h
  rw [this] at he; exact absurd he.2.2 (by decide)

theorem check_dfd (R ctr cpy dest tgt legal X n ap) (s : CC) (a : Nat) (h : a ∈ s.atk) :
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X s).dfd a = s.dfd a := by
  unfold CMove.apply
  rw [prune_dfd]
  show (absorbR false (absorb _)).dfd a = _
  rw [absorbR_false_dfd, absorb_dfd _ a (by simpa [keepPriorAttackers, logC, CMove.apply0, isChk, pruneChangedCreatureControllers, retireWalkerControlTargets] using h)]
  simp [keepPriorAttackers, logC, CMove.apply0, isChk, pruneChangedCreatureControllers, retireWalkerControlTargets]

/-- the combined invariant with the recorded defender d -/
def DfdK (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (c : CC) : Prop := AtkK k c ∧ c.dfd k.1 = d

-- VACUOUS (R74, hsafe_univ_false): superseded by fcRound_dfdR
theorem fcRound_dfdK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (pre c : CC) (hr : RoundNoRegeneration R ctr cpy dest tgt legal X ap pre c k.1) (h : DfdK k d c) : DfdK k d (fcRound R ctr cpy dest tgt legal X ap pre c) := by
  refine ⟨fcRound_atkK R ctr cpy dest tgt legal X ap k hz hsafe hcr pre c hr h.1, ?_⟩
  unfold fcRound; rw [check_dfd _ _ _ _ _ _ _ _ _ _ k.1 (by simpa [trigC] using h.1.1)]
  simpa [trigC] using h.2

-- VACUOUS (R74, hsafe_univ_false): superseded by fcAgain_dfdR
theorem fcAgain_dfdK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (c : CC) (hr : AgainNoRegeneration R ctr cpy dest tgt legal X ap c k.1) (h : DfdK k d c) : DfdK k d (fcAgain R ctr cpy dest tgt legal X ap c) := by
  unfold fcAgain
  refine fcRound_dfdK R ctr cpy dest tgt legal X ap k d hz hsafe hcr _ _ hr ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [annW, withEvs, tchPrune] using h.1.1
  · simpa only [annW, tchPrune, withEvs, setGame] using h.1.2
  · simpa [annW, withEvs, tchPrune] using h.2

-- VACUOUS (R74, hsafe_univ_false): superseded by annLoop_dfdR
theorem annLoop_dfdK (R ctr cpy dest tgt legal X ap) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ∀ c, AgainNoRegeneration R ctr cpy dest tgt legal X ap c k.1) :
    ∀ (n : Nat) (cc : CC), DfdK k d cc → DfdK k d (annLoop R ctr cpy dest tgt legal X ap n cc)
  | 0, _, h => h
  | n + 1, cc, h => by
    unfold annLoop; split
    · exact h
    · exact annLoop_dfdK R ctr cpy dest tgt legal X ap k d hz hsafe hcr hr n _
        (fcAgain_dfdK _ _ _ _ _ _ _ _ k d hz hsafe hcr cc (hr cc) h)

-- VACUOUS (R74, hsafe_univ_false): superseded by fcAct_dfdR
theorem fcAct_dfdK (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (d : ATgt) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ∀ before after, RoundNoRegeneration R ctr cpy dest tgt legal X ap before after k.1)
    (h : DfdK k d (capply R ctr cpy dest tgt legal X m cc)) :
    DfdK k d (fcAct R ctr cpy dest tgt legal X ap m cc) := by
  unfold fcAct fcAfterMove
  refine fcAgain_dfdK _ _ _ _ _ _ _ _ k d hz hsafe hcr _ (hr _ _)
    (fcRound_dfdK _ _ _ _ _ _ _ _ k d hz hsafe hcr _ _ (hr _ _) ⟨⟨?_, ?_⟩, ?_⟩)
  · simpa [annW, withEvs, tchPrune] using h.1.1
  · simpa only [annW, tchPrune, withEvs, setGame] using h.1.2
  · simpa [annW, withEvs, tchPrune] using h.2

/-- THEOREM (GAPS 340 hole 1, 506.4 + 508.4 frame): an attacker of the loop's pass move, attacking
the defender d recorded for it right after the move, is still attacking that SAME recorded defender
(CC.dfd) in the next loop state, under: no SBA kills its record, day/night does not transform it,
it stays a creature, no player lost. -/
-- VACUOUS (R74, hsafe_univ_false): superseded by lstep_dfdR
theorem lstep_dfdK (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (hz : k.2.1 = .battlefield)
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none) (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (hM : DfdK k d (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
      (preAct s (actTg (tgtC s tgt) none) .pass).cc))
    (hsafe : ∀ t, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hrMove : ∀ pre c, RoundNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active pre c k.1)
    (hrAnn : let final := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
             ∀ c, AgainNoRegeneration (rulesC final R) ctr cpy dest (tgtC final tgt) legal X final.pos.active c k.1)
    (hdn : let G := gstep R ctr cpy dest tgt legal X a s i
      k.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : (∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false) ∧
      purgeKeepsController R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)) k.1 = true) :
    DfdK k d (lstep R ctr cpy dest tgt legal X a s i).cc := by
  have h0 : DfdK k d (gstep R ctr cpy dest tgt legal X a s i).cc := by
    rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
    exact fcAct_dfdK _ _ _ _ _ _ _ _ _ _ k d hz hsafe hcr hrMove hM
  have k1 := dnFC_key X _ k hdn h0.1.2
  have h1 : DfdK k d (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc :=
    ⟨⟨dnFC_keep _ _ _ h0.1.1 (onBfId_of_keyC _ k hz (hcr _) k1), k1⟩, h0.2⟩
  have k2 := purgeFC_key R _ k hz hl.1 (fun _ => True) (fun _ => trivial) (fun _ _ => trivial)
    (fun t _ => hsafe t) h1.1.2
  have h2 : DfdK k d (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc :=
    ⟨⟨purgeFC_keep _ _ _ h1.1.1 (onBfId_of_keyC _ k hz (hcr _) k2) hl.2, k2⟩, h1.2⟩
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  unfold annFC; split
  · exact h2
  · exact annLoop_dfdK _ _ _ _ _ _ _ _ k d hz hsafe hcr hrAnn _ _ h2

/-- THEOREM (702.190b + 508.4 + 506.4, lrun form): from a game whose hooks were installed (instFC,
HKAll card data), after any inputs, the pass resolving an untargeted sneak-paid permanent spell
leaves the new permanent ATTACKING (CC.atk) in the next loop state, its 508.4 row (k, n) recording
the defender chosen at sneak time; hyps as run_sneak plus: the row is new and passes joinOK, and
the new permanent stays a creature. No per-state onBfId hypotheses. -/
-- VACUOUS (R74, hsafe_univ_false): superseded by run_sneak_attackingR
theorem run_sneak_attacking (R : Rules) (ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn)
    (i : FIn) (x rest) (o : GO) (dfd : Nat → ATgt) (a' : Nat) (pre : List (List Int)) :
    let s1 := lrun R ctr cpy dest tgt legal X a is1 (instFC s0)
    let s := lrun R ctr cpy dest tgt legal X a is2 s1
    let c := (preAct s (actTg (tgtC s tgt) none) .pass).cc
    let tbl := tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x { c.c.ps.s with stack := rest }
    let G := (sxoRun (effCC tbl x { c.c.ps.s with stack := rest })).g
    gameOver R.table.n s = false → (needProt s && !i.isProt) = false → waitF s = false →
    (out s = true ∨ i = .m .pass none) → s.cc.c.ps.stepDone = false →
    (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false →
    ¬ passesAfterInput R.table.n c.c.ps < passLimit R.table.n c.c.ps.s.g → c.c.ps.s.stack = x :: rest → isSpell x = true →
    tgtC s tgt x = [] → dest x.1 = .battlefield →
    c.c.ps.s.g.ext entersPreparedTag = [] →
    (G.ext 11).any (· == [Int.ofNat x.1]) = false →
    (∀ r ∈ ReplGame.rows G, r.applies (.move x.1 .stack .battlefield {}) = false) →
    G.objs.find? (fun o => o.p.id == x.1 && o.zone == .stack) = some o →
    KwSneak.sneakPaid G o.p.id o.p.name = true →
    pre.find? (fun r => r.head? == some (o.p.id : Int)) = none →
    (∃ post, s1.cc.c.ps.s.g.ext KwSneak.sneakTgtTag = pre ++ snkRow dfd o.p.id a' :: post) →
    (∀ t, ∀ y ∈ (wb t).objs, y.p.id = G.fresh → y.zone = .battlefield → SB.dies (bfView (wb t)) y.p = false) →
    (∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = G.fresh →
      let G' := gstep R ctr cpy dest tgt legal X a s i
      q.1 ∉ X.dnFlipL (X.dnBecome G'.cc.c.ps.s.g G'.dn) G'.cc.c.ps.s.g) →
    ((∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false) ∧
      purgeKeepsController R (dnFC X (gstep R ctr cpy dest tgt legal X a s i)) G.fresh = true) →
    (∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = G.fresh →
      let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK q cc.c.ps.s (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s) →
    (∀ g : Game, ∀ y ∈ g.objs, y.p.id = G.fresh → y.zone = .battlefield → y.p.isCreature = true ∧ y.p.hasType SB.CT.battle = false) →
    (∀ pre c, RoundNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active pre c G.fresh) →
    (let final := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
     ∀ c, AgainNoRegeneration (rulesC final R) ctr cpy dest (tgtC final tgt) legal X final.pos.active c G.fresh) →
    ∃ k n, joinTgt (k, n) = dfd a' ∧
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c
    ((G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk.drop c.joined → joinOK M.c.ps.s.g M.c.ps.active (G.fresh, k, n) 0 M.prot = true →
      regeneratedSince c.c.ps.s.g M.c.ps.s.g G.fresh = false → G.fresh ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.atk) := by
  intro s1 s c tbl G hg hpr hw hi hd hb hn hs hx ht hdx hprep h11 hr hf hp hpre he hsafe hdn hl _hA hcr hrMove hrAnn
  obtain ⟨hH, hJ, hk1⟩ := post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest
  obtain ⟨k, n, hT, hjt⟩ := post_snk _ _ hk1 dfd o.p.id a' pre hpre he
  refine ⟨k, n, hjt, ?_⟩
  intro M hjd hjo hrPass
  have he' := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  obtain ⟨⟨y, hy, hz, hid, _⟩, _⟩ := gpass_sneak_all (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o k n
    hn hs hx hdx hprep h11 hr hf hp hT (fun _ => True) trivial (fun _ _ => trivial)
    (fun t _ y hy e hz => hsafe t y hy e hz)
  have hkz : (keyOf y).2.1 = .battlefield := by simp [keyOf, hz]
  have hk1' : (keyOf y).1 = G.fresh := by simp only [keyOf]; exact hid
  have hid' : ∀ o' : GO, keyOf o' = keyOf y → o'.p.id = G.fresh ∧ o'.zone = .battlefield := by
    intro o' e'
    exact ⟨by have := congrArg Prod.fst e'; simp only [keyOf] at this; rw [this]; exact hid,
      by have := congrArg (fun q => q.2.1) e'; simpa [keyOf, hz] using this⟩
  have r := lstep_atk_keyK R ctr cpy dest tgt legal X a s i (keyOf y) hkz hg hpr hw hi hd hb
    ⟨by rw [hk1']; exact apply_pass_atk _ _ _ _ _ _ _ c _ hjd hjo hrPass, ⟨y, by (try rw [capply_pass]); rw [he'.1]; exact hy, rfl⟩⟩
    (fun t o' ho' e' => hsafe t o' ho' (hid' o' e').1 (hid' o' e').2)
    (fun g o' ho' e' => hcr g o' ho' (hid' o' e').1 (hid' o' e').2)
    (by simpa [hk1'] using hrMove) (by simpa [hk1'] using hrAnn) (hdn _ hk1') ⟨hl.1, by simpa [hk1'] using hl.2⟩
  have r1 := r.1; rw [hk1'] at r1; exact r1

end CR.HookResolve
