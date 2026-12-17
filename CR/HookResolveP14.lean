import CR.HookResolveP13
set_option linter.deprecated false
/-!
# R74 (GAPS 356): reached-state versions of the key / pass / sneak chain (P5..P9)

R73 showed `∀ g` creature hypotheses are unsatisfiable. The P5..P9 chain (fcAct_key, gstep_pass_key,
purgeFC_key, lstep_pass_key, lstep_sneak, lstep_newP, run_sneak) carries the same pattern for SBAs:
`hI : ∀ c : CC, I c.c.ps.s` (or `∀ t, I t`) with `hsafe : ∀ t, I t → ...` forces "no SBA kills a
key-k object on ANY board", false for every k (`hsafe_univ_false`). Here every SBA condition is
asked only of the windows the step actually passes through (P13's WReach / PReach / LReach).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll
open CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP8 CR.KwEntHook

/-- THEOREM (audit, R74): "no SBA kills a key-k object in ANY window state" is false for every k
(a 0-toughness creature with that key exists): with `I` universal, fcAct_key / gstep_pass_key /
purgeFC_key / lstep_pass_key / lstep_sneak / lstep_newP / run_sneak are vacuous. -/
theorem hsafe_univ_false (k : Nat × Zone × Bool × Nat × List Nat) (p : SB.Perm) :
    ¬ (∀ t : WG, ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) := by
  intro h
  let q : SB.Perm := { p with id := k.1, tapped := k.2.2.1, loyalty := k.2.2.2.1, ctrs := k.2.2.2.2, siege := false, creatureOrBattle := true, tough := 0 }
  let o : GO := { zone := k.2.1, p := q }
  have := h { g := { objs := [o], pls := [] } } (layo anyT tyNone ptCre { objs := [o], pls := [] } o)
    (List.mem_singleton_self _)
  simp [layo, upd, updT, tyNone, ptCre, clean_anyT, q, o, keyOf, SB.dies, SB.Perm.isCreature] at this

section
variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat)

/-- the key-k record is present in c -/
def HasK (k : Nat × Zone × Bool × Nat × List Nat) (c : CC) : Prop := ∃ o ∈ c.c.ps.s.g.objs, keyOf o = k

theorem fcRound_keyR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (pre c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : HasK k c) :
    HasK k (fcRound R ctr cpy dest tgt legal X ap pre c) := by
  unfold fcRound
  exact check_keyK R ctr cpy dest tgt legal X ap k hz (WReach R ctr cpy dest tgt legal X ap c0)
    (fun t ht => .step t ht) hsafe _ (.start pre c hc) (trigC_keyK R k _ c h)

theorem fcAgain_keyR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : HasK k c) :
    HasK k (fcAgain R ctr cpy dest tgt legal X ap c) ∧
      Reach R ctr cpy dest tgt legal X ap c0 (fcAgain R ctr cpy dest tgt legal X ap c) := by
  unfold fcAgain
  refine ⟨fcRound_keyR R ctr cpy dest tgt legal X ap c0 k hz hsafe _ _ (.ann c hc) ?_, .round _ _ (.ann c hc)⟩
  simpa only [HasK, annW, tchPrune, withEvs, setGame] using h

theorem annLoop_keyR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) :
    ∀ (n : Nat) (cc : CC), Reach R ctr cpy dest tgt legal X ap c0 cc → HasK k cc →
      HasK k (annLoop R ctr cpy dest tgt legal X ap n cc)
  | 0, _, _, h => h
  | n + 1, cc, hc, h => by
    unfold annLoop; split
    · exact h
    · have r := fcAgain_keyR R ctr cpy dest tgt legal X ap c0 k hz hsafe cc hc h
      exact annLoop_keyR c0 k hz hsafe n _ r.2 r.1

/-- THEOREM (117.5 tail, reached-state form of fcAct_key) -/
theorem fcAct_keyR (m : CMove) (cc : CC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield) :
    let c0 := annW tgt legal (tchPrune R.trinst (withEvs (capply R ctr cpy dest tgt legal X m cc)
      (moveEvents tgt m cc (capply R ctr cpy dest tgt legal X m cc))))
    (∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    HasK k (capply R ctr cpy dest tgt legal X m cc) →
    HasK k (fcAct R ctr cpy dest tgt legal X ap m cc) := by
  intro c0 hsafe h
  unfold fcAct fcAfterMove
  have r := fcRound_keyR R ctr cpy dest tgt legal X ap c0 k hz hsafe cc c0 .base
    (by simpa only [HasK, c0, annW, tchPrune, withEvs, setGame] using h)
  exact (fcAgain_keyR R ctr cpy dest tgt legal X ap c0 k hz hsafe _ (.round _ _ .base) r).1
end

/-- THEOREM (800.4a + 117.5 via gstep, reached-state form of gstep_pass_key) -/
theorem gstep_pass_keyR (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield) :
    let cc := (preAct s (actTg (tgtC s tgt) none) .pass).cc
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X cc
    let c0 := annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst (withEvs M (moveEvents (tgtC s tgt) (.t (.base .pass)) cc M)))
    gameOver R.table.n s = false → (out s = true ∨ i = .m .pass none) → s.cc.c.ps.stepDone = false →
    (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false →
    (∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    HasK k M → HasK k (gstep R ctr cpy dest tgt legal X a s i).cc := by
  intro cc M c0 hg hi hd hb hs h
  rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
  exact fcAct_keyR _ _ _ _ _ _ _ _ _ _ k hz hs h

theorem annFC_keyR (R ctr cpy dest tgt legal X) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active s.cc t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (h : HasK k s.cc) : HasK k (annFC R ctr cpy dest tgt legal X s).cc := by
  unfold annFC; split
  · exact h
  · exact annLoop_keyR _ _ _ _ _ _ _ _ s.cc k hz hsafe _ _ .base h

/-- THEOREM (lstep pass branch, reached-state form of lstep_pass_key): every SBA condition is asked
only of the windows the step passes through (fcAct rounds from the move, purge window, announce
rounds after the purge); the R65 `∀ cc` announce hypothesis is replaced by the WReach one. -/
theorem lstep_pass_keyR (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield) :
    let cc := (preAct s (actTg (tgtC s tgt) none) .pass).cc
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X cc
    let c0 := annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst (withEvs M (moveEvents (tgtC s tgt) (.t (.base .pass)) cc M)))
    let G := gstep R ctr cpy dest tgt legal X a s i
    let D := dnFC X G
    let P := purgeFC R D
    gameOver R.table.n s = false → (needProt s && !i.isProt) = false → waitF s = false →
    (out s = true ∨ i = .m .pass none) → s.cc.c.ps.stepDone = false →
    (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false →
    HasK k M →
    (∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    k.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g →
    (∀ p, lostAt D.cc.c.ps.s.g p = false) →
    (∀ t, PReach D t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ t, WReach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    HasK k (lstep R ctr cpy dest tgt legal X a s i).cc := by
  intro cc M c0 G D P hg hpr hw hi hd hb hM hs1 hdn hl hsP hs2
  have h0 : HasK k G.cc := gstep_pass_keyR R ctr cpy dest tgt legal X a s i k hz hg hi hd hb hs1 hM
  have h1 : HasK k D.cc := dnFC_key X _ k hdn h0
  have h2 : HasK k P.cc := purgeFC_keyR R D k hz hl hsP h1
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  exact annFC_keyR _ _ _ _ _ _ _ P k hz hs2 h2

/-- THEOREM (702.190b on lstep, reached-state form of run_sneak): the sneak creature enters tapped,
joins the attack row and is in the next loop state; SBA conditions only on the resolution window
(LReach), fcAct rounds (WReach c0), purge window (PReach), announce rounds after it (WReach P.cc). -/
theorem run_sneakR (R : Rules) (ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn)
    (i : FIn) (x rest) (o : GO) (dfd : Nat → ATgt) (a' : Nat) (pre : List (List Int)) :
    let s1 := lrun R ctr cpy dest tgt legal X a is1 (instFC s0)
    let s := lrun R ctr cpy dest tgt legal X a is2 s1
    let c := (preAct s (actTg (tgtC s tgt) none) .pass).cc
    let tbl := tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x { c.c.ps.s with stack := rest }
    let W := sxoRun (effCC tbl x { c.c.ps.s with stack := rest })
    let G := W.g
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c
    let c0 := annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst (withEvs M (moveEvents (tgtC s tgt) (.t (.base .pass)) c M)))
    let Gs := gstep R ctr cpy dest tgt legal X a s i
    let D := dnFC X Gs
    let P := purgeFC R D
    let F := fun y : GO => y.p.id = G.fresh ∧ y.zone = .battlefield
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
    (∀ t, LReach (logResolution x (leaveStack W x.1 .battlefield)) t → ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    (∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 t →
      ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    G.fresh ∉ X.dnFlipL (X.dnBecome Gs.cc.c.ps.s.g Gs.dn) Gs.cc.c.ps.s.g →
    (∀ p, lostAt D.cc.c.ps.s.g p = false) →
    (∀ t, PReach D t → ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    (∀ t, WReach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc t →
      ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    ∃ k n, joinTgt (k, n) = dfd a' ∧
    (∃ y ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs,
      y.zone = .battlefield ∧ y.p.id = G.fresh ∧ y.p.tapped = true) ∧
    (G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk ∧
    ((G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk.drop c.joined → joinOK M.c.ps.s.g M.c.ps.active (G.fresh, k, n) 0 M.prot = true →
      regeneratedSince c.c.ps.s.g M.c.ps.s.g G.fresh = false → G.fresh ∈ M.atk) := by
  intro s1 s c tbl W G M c0 Gs D P F hg hpr hw hi hd hb hn hs hx ht hdx hprep h11 hr hf hp hpre he
    hsW hs1 hdn hl hsP hs2
  obtain ⟨hH, hJ, hk1⟩ := post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest
  obtain ⟨k, n, hT, hjt⟩ := post_snk _ _ hk1 dfd o.p.id a' pre hpre he
  refine ⟨k, n, hjt, ?_⟩
  have he' := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  obtain ⟨⟨y, hy, hz, hid, htp⟩, hj⟩ := gpass_sneak_all (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o k n
    hn hs hx hdx hprep h11 hr hf hp hT (LReach (logResolution x (leaveStack W x.1 .battlefield))) .start
    (fun t ht => .step _ t ht) (fun t ht y hy e hz => hsW t ht y hy ⟨e, hz⟩)
  refine ⟨?_, by rw [he'.2]; exact hj, fun h1 h2 h3 => apply_pass_atk _ _ _ _ _ _ _ c _ h1 h2 h3⟩
  have hkz : (keyOf y).2.1 = .battlefield := by simp [keyOf, hz]
  have hk1' : (keyOf y).1 = G.fresh := by simp only [keyOf]; exact hid
  have hid' : ∀ o' : GO, keyOf o' = keyOf y → F o' := by
    intro o' e'
    exact ⟨by have := congrArg Prod.fst e'; simp only [keyOf] at this; rw [this]; exact hid,
      by have := congrArg (fun q => q.2.1) e'; simpa [keyOf, hz] using this⟩
  obtain ⟨y', hy', e⟩ := lstep_pass_keyR R ctr cpy dest tgt legal X a s i (keyOf y) hkz hg hpr hw hi hd hb
    ⟨y, by (try rw [capply_pass]); rw [he'.1]; exact hy, rfl⟩
    (fun t ht o' ho' e' => hs1 t ht o' ho' (hid' o' e'))
    (by rw [hk1']; exact hdn) hl
    (fun t ht o' ho' e' => hsP t ht o' ho' (hid' o' e'))
    (fun t ht o' ho' e' => hs2 t ht o' ho' (hid' o' e'))
  simp only [keyOf, Prod.mk.injEq] at e
  exact ⟨y', hy', by rw [e.2.1, hz], by rw [e.1, hid], by rw [e.2.2.1, htp]⟩

section
variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat)

theorem fcRound_dfdR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1)
    (pre c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : DfdK k d c) :
    DfdK k d (fcRound R ctr cpy dest tgt legal X ap pre c) := by
  refine ⟨fcRound_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr pre c hc h.1, ?_⟩
  unfold fcRound; rw [check_dfd _ _ _ _ _ _ _ _ _ _ k.1 (by simpa [trigC] using h.1.1)]
  simpa [trigC] using h.2

theorem fcAgain_dfdR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1)
    (c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : DfdK k d c) :
    DfdK k d (fcAgain R ctr cpy dest tgt legal X ap c) ∧
      Reach R ctr cpy dest tgt legal X ap c0 (fcAgain R ctr cpy dest tgt legal X ap c) := by
  unfold fcAgain
  refine ⟨fcRound_dfdR R ctr cpy dest tgt legal X ap c0 k d hz hsafe hcr hr _ _ (.ann c hc) ⟨⟨?_, ?_⟩, ?_⟩,
    .round _ _ (.ann c hc)⟩
  · simpa [annW, withEvs, tchPrune] using h.1.1
  · simpa only [annW, tchPrune, withEvs, setGame] using h.1.2
  · simpa [annW, withEvs, tchPrune] using h.2

theorem annLoop_dfdR (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1) :
    ∀ (n : Nat) (cc : CC), Reach R ctr cpy dest tgt legal X ap c0 cc → DfdK k d cc →
      DfdK k d (annLoop R ctr cpy dest tgt legal X ap n cc)
  | 0, _, _, h => h
  | n + 1, cc, hc, h => by
    unfold annLoop; split
    · exact h
    · have r := fcAgain_dfdR R ctr cpy dest tgt legal X ap c0 k d hz hsafe hcr hr cc hc h
      exact annLoop_dfdR c0 k d hz hsafe hcr hr n _ r.2 r.1

theorem fcAct_dfdR (m : CMove) (cc : CC) (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt)
    (hz : k.2.1 = .battlefield) :
    let c0 := annW tgt legal (tchPrune R.trinst (withEvs (capply R ctr cpy dest tgt legal X m cc)
      (moveEvents tgt m cc (capply R ctr cpy dest tgt legal X m cc))))
    (∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1 →
    DfdK k d (capply R ctr cpy dest tgt legal X m cc) →
    DfdK k d (fcAct R ctr cpy dest tgt legal X ap m cc) := by
  intro c0 hsafe hcr hr h
  unfold fcAct fcAfterMove
  have r := fcRound_dfdR R ctr cpy dest tgt legal X ap c0 k d hz hsafe hcr hr cc c0 .base ⟨⟨?_, ?_⟩, ?_⟩
  · exact (fcAgain_dfdR R ctr cpy dest tgt legal X ap c0 k d hz hsafe hcr hr _ (.round _ _ .base) r).1
  · simpa [c0, annW, withEvs, tchPrune] using h.1.1
  · simpa only [c0, annW, tchPrune, withEvs, setGame] using h.1.2
  · simpa [c0, annW, withEvs, tchPrune] using h.2
end

/-- THEOREM (GAPS 340 hole 1, reached-state form of lstep_dfdK): the attacker keeps the SAME
recorded defender into the next loop state; hypotheses as lstep_atk_keyR. -/
theorem lstep_dfdR (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (k : Nat × Zone × Bool × Nat × List Nat) (d : ATgt) (hz : k.2.1 = .battlefield) :
    let cc := (preAct s (actTg (tgtC s tgt) none) .pass).cc
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X cc
    let c0 := annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst (withEvs M (moveEvents (tgtC s tgt) (.t (.base .pass)) cc M)))
    let G := gstep R ctr cpy dest tgt legal X a s i
    let D := dnFC X G
    let P := purgeFC R D
    gameOver R.table.n s = false → (needProt s && !i.isProt) = false → waitF s = false →
    (out s = true ∨ i = .m .pass none) → s.cc.c.ps.stepDone = false →
    (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false →
    DfdK k d M →
    (∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ c, Reach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 k.1 →
    k.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g →
    (∀ o ∈ D.cc.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) →
    ((∀ p, lostAt D.cc.c.ps.s.g p = false) ∧ purgeKeepsController R D k.1 = true) →
    (∀ t, PReach D t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ t, WReach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ c, Reach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc k.1 →
    DfdK k d (lstep R ctr cpy dest tgt legal X a s i).cc := by
  intro cc M c0 G D P hg hpr hw hi hd hb hM hs1 hc1 hr1 hdn hcD hl hsP hs2 hc2 hr2
  have h0 : DfdK k d G.cc := by
    show DfdK k d (gstep R ctr cpy dest tgt legal X a s i).cc
    rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
    exact fcAct_dfdR _ _ _ _ _ _ _ _ _ _ k d hz hs1 hc1 hr1 hM
  have k1 := dnFC_key X _ k hdn h0.1.2
  have h1 : DfdK k d D.cc := ⟨⟨dnFC_keep _ _ _ h0.1.1 (onBfId_of_keyC _ k hz hcD k1), k1⟩, h0.2⟩
  have k2 := purgeFC_keyR R D k hz hl.1 hsP h1.1.2
  have h2 : DfdK k d P.cc := ⟨⟨purgeFC_keep _ _ _ h1.1.1 (onBfId_of_keyC _ k hz (hc2 _ .base) k2) hl.2, k2⟩, h1.2⟩
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  unfold annFC; split
  · exact h2
  · exact annLoop_dfdR _ _ _ _ _ _ _ _ P.cc k d hz hs2 hc2 hr2 _ _ .base h2

/-- THEOREM (R74 non-vacuity, start state only): for one concrete one-object board (a 2/2
creature, no damage, keyed k) the SBA + creature conditions hold at the window START. This only
shows the reached-state hypothesis set is not refuted the way hsafe_univ_false refutes the
universal one; it is NOT a full-run witness (later window states are not checked). -/
theorem nonvac_start (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield) (p : SB.Perm) :
    let q : SB.Perm := { p with id := k.1, tapped := k.2.2.1, loyalty := k.2.2.2.1, ctrs := k.2.2.2.2, siege := false, battleNS := false, creatureOrBattle := true, tough := 2, damage := 0, dt := false, legend := false, des := [], worldTs := none, sagaFinal := none, pw := false, aura := false, cap := none, attached := none }
    let t : WG := { g := { objs := [{ zone := k.2.1, p := q }], pls := [] } }
    (∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) ∧
    (∀ o ∈ t.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) := by
  intro q t
  refine ⟨?_, ?_⟩ <;> intro o ho _
  · simp [t, wb, lay, setPT, setTY] at ho
    subst ho
    simp [upd, updT, tyNone, ptCre, clean_anyT, q, SB.dies, SB.Perm.isCreature, SB.Perm.isLegendary, hz]
  · simp [t] at ho; subst ho; simp [q, SB.Perm.isCreature, SB.Perm.hasType, SB.CT.battle, SB.CT.creature, SB.CT.planeswalker]
