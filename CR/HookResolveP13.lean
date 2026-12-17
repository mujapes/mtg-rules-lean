import CR.HookResolveP12
set_option linter.deprecated false
/-!
# R73 (GAPS 340): non-vacuous restatement of the attacker frame

R72's per-round lemmas took `hcr : ∀ g : Game, ...` (every game's key-k object is a creature) and
`hsafe : ∀ t : WG, ...` (no SBA kills a key-k object in ANY window state). keyOf has no type or
toughness field, so both are unsatisfiable (a game with a non-creature / 0-toughness object of
that key exists): the R72 theorems were vacuous. Here both are carried only over the states the
rounds actually pass through: `Reach c0` (closure of the post-move state under the round
functions) for the creature fact, `WReach` (window states started from a reached round) for SBAs.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll
open CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP8 CR.KwEntHook

section
variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat)

/-- the CC states the announce/check rounds pass through, starting from c0 -/
inductive Reach (c0 : CC) : CC → Prop
  | base : Reach c0 c0
  | round (pre c : CC) : Reach c0 c → Reach c0 (fcRound R ctr cpy dest tgt legal X ap pre c)
  | ann (c : CC) : Reach c0 c → Reach c0 (annW tgt legal (tchPrune R.trinst c))

/-- the window (117.5 SBA loop) states started by a reached round -/
inductive WReach (c0 : CC) : WG → Prop
  | start (pre c : CC) : Reach R ctr cpy dest tgt legal X ap c0 c →
      WReach c0 (syncSiegePending (trigC R.abil R.tmore R.tonce pre.c.ps.s.g c).c.ps.s)
  | step (t : WG) : WReach c0 t → WReach c0 (wstepL R.abil t)
end

/-- The identity does not regenerate in any of the reached check rounds. -/
abbrev ReachNoRegeneration (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (X : RCtx) (ap : Nat) (start : CC) (id : Nat) : Prop :=
  ∀ pre c, Reach R ctr cpy dest tgt legal X ap start c →
    RoundNoRegeneration R ctr cpy dest tgt legal X ap pre c id

/-- THEOREM (603.3d + 117.5 + 506.4, reached-state form): a round on a reached state keeps AtkK,
if the key-k object is a creature in reached states and no SBA kills it in reached windows -/
theorem fcRound_atkR (R ctr cpy dest tgt legal X ap) (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1)
    (pre c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : AtkK k c) :
    AtkK k (fcRound R ctr cpy dest tgt legal X ap pre c) := by
  have hk : ∃ o ∈ (fcRound R ctr cpy dest tgt legal X ap pre c).c.ps.s.g.objs, keyOf o = k := by
    unfold fcRound
    exact check_keyK R ctr cpy dest tgt legal X ap k hz (WReach R ctr cpy dest tgt legal X ap c0)
      (fun t ht => .step t ht) hsafe _ (.start pre c hc) (trigC_keyK R k _ c h.2)
  exact ⟨fcRound_keep _ _ _ _ _ _ _ _ _ _ _ h.1
    (onBfId_of_keyC _ k hz (hcr _ (.round pre c hc)) hk) (hr pre c hc), hk⟩

theorem fcAgain_atkR (R ctr cpy dest tgt legal X ap) (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1)
    (c : CC) (hc : Reach R ctr cpy dest tgt legal X ap c0 c) (h : AtkK k c) :
    AtkK k (fcAgain R ctr cpy dest tgt legal X ap c) ∧
      Reach R ctr cpy dest tgt legal X ap c0 (fcAgain R ctr cpy dest tgt legal X ap c) := by
  unfold fcAgain
  refine ⟨fcRound_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr _ _ (.ann c hc) ⟨?_, ?_⟩,
    .round _ _ (.ann c hc)⟩
  · simpa [annW, withEvs, tchPrune] using h.1
  · simpa only [annW, tchPrune, withEvs, setGame] using h.2

theorem annLoop_atkR (R ctr cpy dest tgt legal X ap) (c0 : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1) :
    ∀ (n : Nat) (cc : CC), Reach R ctr cpy dest tgt legal X ap c0 cc → AtkK k cc →
      AtkK k (annLoop R ctr cpy dest tgt legal X ap n cc)
  | 0, _, _, h => h
  | n + 1, cc, hc, h => by
    unfold annLoop; split
    · exact h
    · have r := fcAgain_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr cc hc h
      exact annLoop_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr n _ r.2 r.1

/-- THEOREM (one accepted input, reached-state form): AtkK right after the move survives fcAct.
c0 is the state fcAct's first round starts from (the move's result after annW/tchPrune/withEvs). -/
theorem fcAct_atkR (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield) :
    let c0 := annW tgt legal (tchPrune R.trinst (withEvs (capply R ctr cpy dest tgt legal X m cc)
      (moveEvents tgt m cc (capply R ctr cpy dest tgt legal X m cc))))
    (∀ t, WReach R ctr cpy dest tgt legal X ap c0 t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) →
    (∀ c, Reach R ctr cpy dest tgt legal X ap c0 c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration R ctr cpy dest tgt legal X ap c0 k.1 →
    AtkK k (capply R ctr cpy dest tgt legal X m cc) →
    AtkK k (fcAct R ctr cpy dest tgt legal X ap m cc) := by
  intro c0 hsafe hcr hr h
  unfold fcAct fcAfterMove
  have r := fcRound_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr cc c0 .base ⟨?_, ?_⟩
  · exact (fcAgain_atkR R ctr cpy dest tgt legal X ap c0 k hz hsafe hcr hr _ (.round _ _ .base) r).1
  · simpa [c0, annW, withEvs, tchPrune] using h.1
  · simpa only [c0, annW, tchPrune, withEvs, setGame] using h.2

/-- the purge step's window (settleC's 117.5 check) states -/
inductive PReach (s : FC) : WG → Prop
  | start : PReach s (syncSiegePending (pcs s).ps.s)
  | step (abil) (t : WG) : PReach s t → PReach s (wstepL abil t)

/-- 704 + 117.5: the purge step keeps a record no SBA kills in ITS window (reached-state form of
purgeFC_key, whose `hI : ∀ t, I t` made hsafe universal) -/
theorem purgeFC_keyR (R : Rules) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hl : ∀ p, lostAt s.cc.c.ps.s.g p = false)
    (hsafe : ∀ t, PReach s t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) :
    KeyK k s.cc.c.ps.s (purgeFC R s).cc.c.ps.s := by
  rintro ⟨o, ho, hk⟩
  have h1 : ∃ o ∈ (pcs s).ps.s.g.objs, keyOf o = k := by
    refine ⟨ctlO (purgeAll s.cc.c.ps.s).g o, ?_, (ctlO_key _ _).trans hk⟩
    simp only [pcs, ctlW, ctlG, setCtl, purgeAll, purgeFold_none _ _ hl]
    exact List.mem_map_of_mem ho
  simp only [purgeFC_state, settleC]
  split
  · exact h1
  · simp only [TMove.apply, setGame]
    exact window_key R.abil _ _ _ k hz (PReach s) .start (fun t ht => .step _ t ht) hsafe (syncSiegePending_keyK k _ h1)

theorem annFC_atkR (R ctr cpy dest tgt legal X) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hz : k.2.1 = .battlefield)
    (hsafe : ∀ t, WReach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active s.cc t →
      ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hcr : ∀ c, Reach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active s.cc c →
      ∀ o ∈ c.c.ps.s.g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hr : ReachNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active s.cc k.1)
    (h : AtkK k s.cc) : AtkK k (annFC R ctr cpy dest tgt legal X s).cc := by
  unfold annFC; split
  · exact h
  · exact annLoop_atkR _ _ _ _ _ _ _ _ s.cc k hz hsafe hcr hr _ _ .base h

/-- THEOREM (GAPS 340, reached-state form of lstep_atk_keyK): every SBA / creature condition is
asked only of states the step passes through: fcAct's rounds (Reach/WReach from the move), the
day/night game, the purge window (PReach), the announce rounds after it (Reach/WReach from P). -/
theorem lstep_atk_keyR (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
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
    AtkK k M →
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
    AtkK k (lstep R ctr cpy dest tgt legal X a s i).cc := by
  intro cc M c0 G D P hg hpr hw hi hd hb hM hs1 hc1 hr1 hdn hcD hl hsP hs2 hc2 hr2
  have h0 : AtkK k G.cc := by
    show AtkK k (gstep R ctr cpy dest tgt legal X a s i).cc
    rw [gstep_pass_cc R ctr cpy dest tgt legal X a s i hg hi hd hb]
    exact fcAct_atkR _ _ _ _ _ _ _ _ _ _ k hz hs1 hc1 hr1 hM
  have k1 := dnFC_key X _ k hdn h0.2
  have h1 : AtkK k D.cc := ⟨dnFC_keep _ _ _ h0.1 (onBfId_of_keyC _ k hz hcD k1), k1⟩
  have k2 := purgeFC_keyR R D k hz hl.1 hsP h1.2
  have h2 : AtkK k P.cc := ⟨purgeFC_keep _ _ _ h1.1 (onBfId_of_keyC _ k hz (hc2 _ .base) k2) hl.2, k2⟩
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]
  exact annFC_atkR _ _ _ _ _ _ _ P k hz hs2 hc2 hr2 h2

/-- THEOREM (audit, R72 vacuity): the R72 creature hypothesis `∀ g : Game, ∀ o ∈ g.objs, keyOf o = k
→ o.p.isCreature` is false for EVERY k (keyOf has no type field): fcRound_atkK .. run_sneak_attacking
were vacuous. -/
theorem hcr_univ_false (k : Nat × Zone × Bool × Nat × List Nat) (p : SB.Perm) :
    ¬ (∀ g : Game, ∀ o ∈ g.objs, keyOf o = k → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) := by
  intro h
  let q : SB.Perm := { p with id := k.1, tapped := k.2.2.1, loyalty := k.2.2.2.1, ctrs := k.2.2.2.2, siege := true }
  have := h { objs := [{ zone := k.2.1, p := q }], pls := [] } _ (List.mem_singleton_self _) rfl
  simp [q, SB.Perm.isCreature] at this

/-- window states reached from one start (the resolution window of gpassPrepared) -/
inductive LReach (w : WG) : WG → Prop
  | start : LReach w w
  | step (abil) (t : WG) : LReach w t → LReach w (wstepL abil t)

/-- THEOREM (702.190b + 508.4 + 506.4, lrun form, reached-state hypotheses): as
run_sneak_attacking, but every SBA / creature hypothesis is asked only of states the pass actually
passes through (resolution window LReach, fcAct rounds, day/night game, purge window, announce
rounds), so it is not vacuous. The unused `∀ cc` announce hypothesis of R72 is dropped. -/
theorem run_sneak_attackingR (R : Rules) (ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn)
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
    (∀ c', Reach (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 c' →
      ∀ y ∈ c'.c.ps.s.g.objs, F y → y.p.isCreature = true ∧ y.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active c0 G.fresh →
    G.fresh ∉ X.dnFlipL (X.dnBecome Gs.cc.c.ps.s.g Gs.dn) Gs.cc.c.ps.s.g →
    (∀ y ∈ D.cc.c.ps.s.g.objs, F y → y.p.isCreature = true ∧ y.p.hasType SB.CT.battle = false) →
    ((∀ p, lostAt D.cc.c.ps.s.g p = false) ∧ purgeKeepsController R D G.fresh = true) →
    (∀ t, PReach D t → ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    (∀ t, WReach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc t →
      ∀ y ∈ (wb t).objs, F y → SB.dies (bfView (wb t)) y.p = false) →
    (∀ c', Reach (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc c' →
      ∀ y ∈ c'.c.ps.s.g.objs, F y → y.p.isCreature = true ∧ y.p.hasType SB.CT.battle = false) →
    ReachNoRegeneration (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active P.cc G.fresh →
    ∃ k n, joinTgt (k, n) = dfd a' ∧
    ((G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk.drop c.joined → joinOK M.c.ps.s.g M.c.ps.active (G.fresh, k, n) 0 M.prot = true →
      regeneratedSince c.c.ps.s.g M.c.ps.s.g G.fresh = false → G.fresh ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.atk) := by
  intro s1 s c tbl W G M c0 Gs D P F hg hpr hw hi hd hb hn hs hx ht hdx hprep h11 hr hf hp hpre he
    hsW hs1 hc1 hr1 hdn hcD hl hsP hs2 hc2 hr2
  obtain ⟨hH, hJ, hk1⟩ := post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest
  obtain ⟨k, n, hT, hjt⟩ := post_snk _ _ hk1 dfd o.p.id a' pre hpre he
  refine ⟨k, n, hjt, ?_⟩
  intro hjd hjo hrPass
  have he' := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  obtain ⟨⟨y, hy, hz, hid, _⟩, _⟩ := gpass_sneak_all (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o k n
    hn hs hx hdx hprep h11 hr hf hp hT (LReach (logResolution x (leaveStack W x.1 .battlefield))) .start
    (fun t ht => .step _ t ht) (fun t ht y hy e hz => hsW t ht y hy ⟨e, hz⟩)
  have hkz : (keyOf y).2.1 = .battlefield := by simp [keyOf, hz]
  have hk1' : (keyOf y).1 = G.fresh := by simp only [keyOf]; exact hid
  have hid' : ∀ o' : GO, keyOf o' = keyOf y → F o' := by
    intro o' e'
    exact ⟨by have := congrArg Prod.fst e'; simp only [keyOf] at this; rw [this]; exact hid,
      by have := congrArg (fun q => q.2.1) e'; simpa [keyOf, hz] using this⟩
  have r := lstep_atk_keyR R ctr cpy dest tgt legal X a s i (keyOf y) hkz hg hpr hw hi hd hb
    ⟨by rw [hk1']; exact apply_pass_atk _ _ _ _ _ _ _ c _ hjd hjo hrPass, ⟨y, by rw [he'.1]; exact hy, rfl⟩⟩
    (fun t ht o' ho' e' => hs1 t ht o' ho' (hid' o' e'))
    (fun c' hc o' ho' e' => hc1 c' hc o' ho' (hid' o' e'))
    (by simpa [hk1'] using hr1)
    (by rw [hk1']; exact hdn)
    (fun o' ho' e' => hcD o' ho' (hid' o' e')) ⟨hl.1, by simpa [hk1'] using hl.2⟩
    (fun t ht o' ho' e' => hsP t ht o' ho' (hid' o' e'))
    (fun t ht o' ho' e' => hs2 t ht o' ho' (hid' o' e'))
    (fun c' hc o' ho' e' => hc2 c' hc o' ho' (hid' o' e'))
    (by simpa [hk1'] using hr2)
  have r1 := r.1; rw [hk1'] at r1; exact r1

end CR.HookResolve
