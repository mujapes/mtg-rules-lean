import CR.HookResolveP6
import CR.GameLeaveAll
set_option linter.deprecated false
/-!
# R66 (GAPS 340): a record made by an accepted pass survives the lstep wrappers

lstep = annFC ∘ purgeFC ∘ dnFC ∘ gstep (when no free-cast window waits). Each wrapper keeps a
battlefield record k (keyOf: id, zone, tapped, loyalty, counters) under a plain hypothesis:
- dnFC: the object is not among the permanents the day/night check transforms (card data
  RCtx.dnFlipL on this board); transformed ones get a new face/timestamp (712.8d/e, 613.7g).
- purgeFC: no player has lost (800.4a: otherwise owner/controller leaving may remove it); the
  layer-2 recomputation (613.1b) keeps the record; the settleC window (117.5) keeps it while no
  SBA kills it (same invariant I as gstep_pass_key).
- annFC: every 603.3d announce round (fcAgain) keeps the record (card-data condition: the effects
  that resolve during announcements leave it alone).
NOT covered: the dropFC branch (608.2g window closing), the final sneak/compleated/impending lstep
theorems (they need gpass_* matched to gstep_pass_key's hk).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

theorem dnO_notin (X : RCtx) (l : List Nat) (g : Game) (o : GO) (h : o.p.id ∉ l) :
    dnO { g with tback := flipT l g.tback, tfq := l.map (fun i => (i, X.dnFace { g with tback := flipT l g.tback } i)) } o = o := by
  unfold dnO tfO; split
  · rw [List.find?_eq_none.mpr]
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
    simp; intro he; subst he; exact h hi
  · rfl

/-- THEOREM (702.145, 712.8): the day/night check keeps a record unless it transforms that object -/
theorem dnFC_key (X : RCtx) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hn : k.1 ∉ X.dnFlipL (X.dnBecome s.cc.c.ps.s.g s.dn) s.cc.c.ps.s.g) :
    KeyK k s.cc.c.ps.s (dnFC X s).cc.c.ps.s := by
  rintro ⟨o, ho, hk⟩
  refine ⟨o, ?_, hk⟩
  simp only [dnFC, prune, setGame, dnTf]
  rw [List.mem_map]; refine ⟨o, ho, dnO_notin X _ _ o ?_⟩
  subst hk; exact fun h => hn (List.mem_filter.mp h).1

theorem purgeFold_none : ∀ (l : List Nat) (s : WG), (∀ p, lostAt s.g p = false) →
    l.foldl (fun s p => if lostAt s.g p then purge p s else s) s = s
  | [], _, _ => rfl
  | p :: l, s, h => by simp only [List.foldl, h p]; exact purgeFold_none l s h

theorem ctlO_key (g : Game) (o : GO) : keyOf (ctlO g o) = keyOf o := by
  unfold ctlO; split
  · split <;> simp [keyOf, SB.Perm.setF, removeRingBearer]
  · rfl

/-- THEOREM (800.4a + 613.1b + 117.5): the purge step keeps a battlefield record when nobody has
lost and no SBA kills it -/
-- VACUOUS (R74, hsafe_univ_false): superseded by purgeFC_keyR
theorem purgeFC_key (R : Rules) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hl : ∀ p, lostAt s.cc.c.ps.s.g p = false)
    (I : WG → Prop) (hI : ∀ t, I t) (hpres : ∀ t, I t → I (wstepL R.abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false) :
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
    exact window_key R.abil _ _ _ k hz I (hI _) hpres hsafe (syncSiegePending_keyK k _ h1)

/-- THEOREM (603.3d): the announce loop keeps a record when every announce round does -/
-- SUSPECT (R76, ∀-state hA, unsat not proved): superseded by HookResolveP14.annFC_keyR
theorem annFC_key (R ctr cpy dest tgt legal X) (s : FC) (k : Nat × Zone × Bool × Nat × List Nat)
    (hA : ∀ cc : CC, KeyK k cc.c.ps.s
      (fcAgain (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active cc).c.ps.s) :
    KeyK k s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  intro h; unfold annFC; split
  · exact h
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => ∃ o ∈ cc.c.ps.s.g.objs, keyOf o = k) (fun cc hc => hA cc hc) annFuel s.cc h

/-- THEOREM (lstep, pass branch): the record an accepted pass's move leaves is in the next loop
state, given gstep_pass_key's hypotheses, no 310.11 protector wait, no 608.2g free-cast window,
and the three wrapper conditions above on the intermediate states -/
-- VACUOUS (R74, hsafe_univ_false): superseded by lstep_pass_keyR
theorem lstep_pass_key (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hpr : (needProt s && !i.isProt) = false) (hw : waitF s = false)
    (hi : out s = true ∨ i = .m .pass none)
    (hd : s.cc.c.ps.stepDone = false)
    (hb : (actBlocked R s .pass || actTgtBad legal (actTg (tgtC s tgt) none) s.cc.c.ps.s.g .pass
            || actGrpBad R s.cc.c.ps.s.g (actTg (tgtC s tgt) none) .pass) = false)
    (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (I : WG → Prop) (hI : ∀ t, I t) (hpres : ∀ t, I t → I (wstepL (rulesC s R).abil t))
    (hpresR : ∀ t, I t → I (wstepL R.abil t))
    (hsafe : ∀ t, I t → ∀ o ∈ (wb t).objs, keyOf o = k → SB.dies (bfView (wb t)) o.p = false)
    (hk : ∃ o ∈ (capply (rulesC s R) ctr cpy dest (tgtC s tgt) legal X (CMove.t (.base .pass))
                 (preAct s (actTg (tgtC s tgt) none) .pass).cc).c.ps.s.g.objs, keyOf o = k)
    (hdn : let G := gstep R ctr cpy dest tgt legal X a s i
      k.1 ∉ X.dnFlipL (X.dnBecome G.cc.c.ps.s.g G.dn) G.cc.c.ps.s.g)
    (hl : ∀ p, lostAt (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g p = false)
    (hA : let P := purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))
      ∀ cc : CC, KeyK k cc.c.ps.s (fcAgain (rulesC P R) ctr cpy dest (tgtC P tgt) legal X P.pos.active cc).c.ps.s) :
    ∃ o ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.objs, keyOf o = k := by
  have h0 := gstep_pass_key R ctr cpy dest tgt legal X a s i hg hi hd hb k hz I (fun c => hI _) hpres hsafe hk
  have h1 := dnFC_key X _ k hdn h0
  have h2 := purgeFC_key R _ k hz hl I hI hpresR hsafe h1
  have h3 := annFC_key R ctr cpy dest tgt legal X _ k hA h2
  unfold lstep; rw [if_neg (by simp [hg, hpr]), if_neg (by simp [hw])]; exact h3

end CR.HookResolve
