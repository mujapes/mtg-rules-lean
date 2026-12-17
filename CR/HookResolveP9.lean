import CR.HookResolveP8
set_option linter.deprecated false
/-!
# R68 (GAPS 340): the hooks on the post-effect game are derived, not assumed

R67's final theorems read the entry hooks (entH = sneakH / compH / impH, entJ = sneakJ) and the ext 23
defender row on the game after the spell's own effect (postG). Here: in an lrun from an installed state
(instFC) under the card-data conditions HKAll, the reached state has entH = allH, entJ = sneakJ (lrun_hk),
the pass move's preAct is the identity, and the spell's own effect (effCC with the masked table tblT,
then sxoRun) keeps the hooks and only appends ext 23 rows (effCC_hk, sxoRun_hk, mask_HKD). So
post_hooks gives the installed hooks on postG, and a 508.4 defender row written at cast in an earlier
state of the run is still read on postG (post_snk). With allH (all three hooks at once, KwEntHook
all_tapped / all_loyalty / all_ctrs): run_sneak, run_comp_loy, run_imp_ctrs.
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll
open CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP8 CR.KwEntHook

/-- 702.190b on moveStackObj with all three hooks installed (allH) -/
theorem sneak_loop_all (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid g o.p.id o.p.name = true) (k n : Nat) (ht : KwSneak.sneakTgt g o.p.id = some (k, n)) :
    (∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p.id = g.fresh ∧ x.p.tapped = true) ∧
    (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk := by
  obtain ⟨x, hx, hz, hxp⟩ := resolve_obj g t o hf
  exact KwEntHook.sneak_loop g t o hf hp k n ht

/-- gpass_sneak with allH in place of sneakH -/
theorem gpass_sneak_all (t : CR.Table) (abil tbl dest) (p : PS) (x rest) (o : GO) (k n : Nat)
    (hn : ¬ passesAfterInput t.n p < passLimit t.n p.s.g) (hs : p.s.stack = x :: rest) (hx : isSpell x = true)
    (hd : dest x.1 = .battlefield) (hprep : p.s.g.ext entersPreparedTag = [])
    (h11 : ((sxoRun (effCC tbl x { p.s with stack := rest })).g.ext 11).any (· == [Int.ofNat x.1]) = false)
    (hr : ∀ r ∈ ReplGame.rows (sxoRun (effCC tbl x { p.s with stack := rest })).g, r.applies (.move x.1 .stack .battlefield {}) = false)
    (hf : (sxoRun (effCC tbl x { p.s with stack := rest })).g.objs.find?
      (fun o => o.p.id == x.1 && o.zone == .stack) = some o)
    (hp : KwSneak.sneakPaid (sxoRun (effCC tbl x { p.s with stack := rest })).g o.p.id o.p.name = true)
    (ht : KwSneak.sneakTgt (sxoRun (effCC tbl x { p.s with stack := rest })).g o.p.id = some (k, n))
    (I : WG → Prop) (hI : I (logResolution x (leaveStack (sxoRun (effCC tbl x { p.s with stack := rest })) x.1 .battlefield)))
    (hpres : ∀ t, I t → I (wstepL abil t))
    (hsafe : ∀ t, I t → ∀ y ∈ (wb t).objs, y.p.id = (sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh →
      y.zone = .battlefield → SB.dies (bfView (wb t)) y.p = false) :
    (∃ y ∈ (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.objs, y.zone = .battlefield ∧
      y.p.id = (sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh ∧ y.p.tapped = true) ∧
    ((sxoRun (effCC tbl x { p.s with stack := rest })).g.fresh, k, n) ∈
      (gpassPrepared t abil (fun key s => logResolution key (effF tbl dest key s)) p).s.g.joinAtk := by
  have hg := leave_perm_g _ x.1 h11 hr
  obtain ⟨⟨y, hy, hz, hid, htp⟩, hj⟩ := sneak_loop_all _ x.1 o hf hp k n ht
  rw [gpass_perm t abil tbl dest p x rest hn hs hx hd hprep h11]
  refine ⟨?_, ?_⟩
  · obtain ⟨y', hy', e⟩ := window_key abil t.n p.active _ (keyOf y) (by simp [keyOf, hz]) I hI hpres
      (fun t' ht' o' ho' e' => hsafe t' ht' o' ho' (by rw [← hid]; exact congrArg Prod.fst e')
        (by have := congrArg (fun q => q.2.1) e'; simp only [keyOf] at this; rw [this, hz]))
      ⟨y, by simpa only [logResolution, hg] using hy, rfl⟩
    simp only [keyOf, Prod.mk.injEq] at e
    exact ⟨y', hy', by rw [e.2.1, hz], by rw [e.1, hid], by rw [e.2.2.1, htp]⟩
  · rw [window_joinAtk]; simpa only [logResolution, hg] using hj

/-- the spell's own effect (masked table, then sxoRun) keeps hooks and ext 23 rows under HKAll -/
theorem postT_hk (R : Rules) (X : RCtx) (h : HKAll R X) (ctr cpy : (Nat × Nat) → Option Nat)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : FC) (x rest) :
    HK s.cc.c.ps.s.g (postG (tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { s.cc.c.ps.s with stack := rest }) x s.cc.c.ps rest) := by
  have hT : ∀ y, HKD ((tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { s.cc.c.ps.s with stack := rest }) y).1 := fun y => by
    simp only [tblT, maskTbl, maskE]
    apply mask_HKD
    unfold refTbl
    split
    · trivial
    · exact mask_HKD _ _ _ (h.loop s y)
  exact (effCC_hk _ hT x { s.cc.c.ps.s with stack := rest }).trans (sxoRun_hk _)

/-- THEOREM: in a run from an installed state under HKAll, the post-effect game of the pass has the
installed hooks; an ext 23 row in an earlier state s1 of the run is still there (prefix) -/
theorem post_hooks (R ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn) (x rest) :
    let s1 := lrun R ctr cpy dest tgt legal X a is1 (instFC s0)
    let s := lrun R ctr cpy dest tgt legal X a is2 s1
    let g := postG (tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { s.cc.c.ps.s with stack := rest }) x s.cc.c.ps rest
    g.entH = allH ∧ g.entJ = sneakJ ∧ HK s1.cc.c.ps.s.g g := by
  intro s1 s g
  have hK := stepKeeps_of R X h ctr cpy dest tgt legal a
  have h2 := (lrun_hk R ctr cpy dest tgt legal X a hK is2 s1).trans (postT_hk R X h ctr cpy tgt legal s x rest)
  have h1 := (lrun_hk R ctr cpy dest tgt legal X a hK is1 (instFC s0)).trans h2
  exact ⟨h1.1, h1.2.1, h2⟩

/-- THEOREM: a 508.4 defender row written (at cast) in state s1 is read on the post-effect game -/
theorem post_snk (g1 g : Game) (hk : HK g1 g) (dfd : Nat → ATgt) (sp a' : Nat) (pre : List (List Int))
    (hpre : pre.find? (fun r => r.head? == some (sp : Int)) = none)
    (he : ∃ post, g1.ext KwSneak.sneakTgtTag = pre ++ snkRow dfd sp a' :: post) :
    ∃ k n, KwSneak.sneakTgt g sp = some (k, n) ∧ joinTgt (k, n) = dfd a' := by
  obtain ⟨post, he⟩ := he
  obtain ⟨more, hm⟩ := hk.2.2
  refine snk_read _ dfd sp a' pre hpre ⟨post ++ more, ?_⟩
  rw [← hm, he]; simp

/-- THEOREM (702.190b on lstep, hooks derived): R67 lstep_sneak in a run from an installed state under
HKAll; the defender row is the one written at cast in an earlier state s1 of the run (ext 23) -/
-- VACUOUS (R74, hsafe_univ_false): superseded by run_sneakR
theorem run_sneak (R : Rules) (ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn)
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
    (∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false) →
    (∀ q : Nat × Zone × Bool × Nat × List Nat, q.1 = G.fresh →
      let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK q cc.c.ps.s (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s) →
    ∃ k n, joinTgt (k, n) = dfd a' ∧
    let M := (CMove.t (.base .pass)).apply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c
    (∃ y ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs,
      y.zone = .battlefield ∧ y.p.id = G.fresh ∧ y.p.tapped = true) ∧
    (G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk ∧
    ((G.fresh, k, n) ∈ M.c.ps.s.g.joinAtk.drop c.joined → joinOK M.c.ps.s.g M.c.ps.active (G.fresh, k, n) 0 M.prot = true →
      regeneratedSince c.c.ps.s.g M.c.ps.s.g G.fresh = false → G.fresh ∈ M.atk) := by
  intro s1 s c tbl G hg hpr hw hi hd hb hn hs hx ht hdx hprep h11 hr hf hp hpre he hsafe hdn hl hA
  obtain ⟨hH, hJ, hk1⟩ := post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest
  obtain ⟨k, n, hT, hjt⟩ := post_snk _ G hk1 dfd o.p.id a' pre hpre he
  refine ⟨k, n, hjt, ?_⟩
  intro M
  have he' := apply_pass_eq (rulesC s R) ctr cpy dest (tgtC s tgt) legal X c x rest hs hx ht
  obtain ⟨⟨y, hy, hz, hid, htp⟩, hj⟩ := gpass_sneak_all (rulesC s R).table (rulesC s R).abil tbl dest c.c.ps x rest o k n
    hn hs hx hdx hprep h11 hr hf hp hT (fun _ => True) trivial (fun _ _ => trivial)
    (fun t _ y hy e hz => hsafe t y hy e hz)
  refine ⟨?_, by rw [he'.2]; exact hj, fun h1 h2 h3 => apply_pass_atk _ _ _ _ _ _ _ c _ h1 h2 h3⟩
  have hkz : (keyOf y).2.1 = .battlefield := by simp [keyOf, hz]
  have hk1' : (keyOf y).1 = G.fresh := by simp only [keyOf]; exact hid
  obtain ⟨y', hy', e⟩ := lstep_pass_key R ctr cpy dest tgt legal X a s i hg hpr hw hi hd hb (keyOf y) hkz
    (fun _ => True) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun t _ o' ho' e' => hsafe t o' ho' (by have := congrArg Prod.fst e'; simp only [keyOf] at this; rw [this]; exact hid)
      (by have := congrArg (fun q => q.2.1) e'; simpa [keyOf, hz] using this))
    ⟨y, by (try rw [capply_pass]); rw [he'.1]; exact hy, rfl⟩ (hdn _ hk1') hl (hA _ hk1')
  simp only [keyOf, Prod.mk.injEq] at e
  exact ⟨y', hy', by rw [e.2.1, hz], by rw [e.1, hid], by rw [e.2.2.1, htp]⟩

/-- THEOREM (702.150a, hooks derived): compleated loyalty on the post-effect game of a run's pass -/
theorem run_comp_loy (R ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn) (x rest)
    (o y : GO) (e : Nat × Nat) :
    let s := lrun R ctr cpy dest tgt legal X a is2 (lrun R ctr cpy dest tgt legal X a is1 (instFC s0))
    let g := postG (tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { s.cc.c.ps.s with stack := rest }) x s.cc.c.ps rest
    g.phyl.find? (·.1 == o.p.id) = some e → g.entCp o = 0 → keyOf y = newKey g o →
    y.zone = .battlefield ∧ y.p.loyalty = (baseP g o).loyalty - 2 * e.2 := by
  intro s g he hcp hk
  have hH := (post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest).1
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨hk.2.1, by rw [hk.2.2.2.1, entCopyZ_none _ _ _ _ hcp, comp_loop _ o e he]; rfl⟩

/-- THEOREM (702.176a, hooks derived): impending time counters on the post-effect game of a run's pass -/
theorem run_imp_ctrs (R ctr cpy dest tgt legal X a) (h : HKAll R X) (s0 : FC) (is1 is2 : List FIn) (x rest)
    (o y : GO) :
    let s := lrun R ctr cpy dest tgt legal X a is2 (lrun R ctr cpy dest tgt legal X a is1 (instFC s0))
    let g := postG (tblT (fun y => ((rulesC s R).eff y, ctr y, cpy y)) (tgtC s tgt) legal x
      { s.cc.c.ps.s with stack := rest }) x s.cc.c.ps rest
    faceDownEntry g o = false → keyOf y = newKey g o →
    y.zone = .battlefield ∧ ∃ more, y.p.ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 ++ more := by
  intro s g up hk
  have hH := (post_hooks R ctr cpy dest tgt legal X a h s0 is1 is2 x rest).1
  simp only [keyOf, newKey, Prod.mk.injEq] at hk
  exact ⟨hk.2.1, by rw [hk.2.2.2.2, entCopyZ_ctrs]; exact imp_loop _ o up⟩

end CR.HookResolve
