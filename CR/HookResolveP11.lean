import CR.HookResolveP10
set_option linter.deprecated false
/-!
# R71 (GAPS 340 hole 1, part): onBfId of the sneak attacker from the key-record lemmas

Bridge (506.4): a battlefield record (id F, zone battlefield) that is a creature gives onBfId F.
With it the dnFC (702.145) and purgeFC (SBA window) onBfId hypotheses of lstep_atk_keep follow
from gstep_pass_key + dnFC_key + purgeFC_key under: no SBA kills the record, no day/night
transform of F, no player lost, and every battlefield object with id F is a creature
(no type-changing effect removes creature-ness: the remaining legitimate 506.4 removal).
-/
namespace CR.HookResolve
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- 506.4 bridge: a battlefield key record whose id is a creature on the battlefield gives onBfId -/
theorem onBfId_of_key (g : Game) (k : Nat × Zone × Bool × Nat × List Nat) (hz : k.2.1 = .battlefield)
    (hc : ∀ o ∈ g.objs, o.p.id = k.1 → o.zone = .battlefield → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (h : ∃ o ∈ g.objs, keyOf o = k) : onBfId g k.1 = true := by
  obtain ⟨o, ho, hk⟩ := h
  have hid : o.p.id = k.1 := by rw [← hk]; rfl
  have hzo : o.zone = .battlefield := by rw [← hz, ← hk]; rfl
  unfold onBfId
  rw [List.any_eq_true]
  exact ⟨o, ho, by simp [hid, onBf, hzo, (hc o ho hid hzo).1, (hc o ho hid hzo).2]⟩

/-- THEOREM (506.4 + 702.145 + 704.3): the sneak record that survives the pass move is on the
battlefield (onBfId) after dnFC and after purgeFC of the same lstep: the hdn / hpu hypotheses of
lstep_atk_keep derived from the key lemmas -/
-- VACUOUS (R74, hsafe_univ_false): superseded by lstep_atk_keyR
theorem lstep_pass_onBf (R : Rules) (ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hi : out s = true ∨ i = .m .pass none)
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
    (hcD : ∀ o ∈ (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g.objs,
      o.p.id = k.1 → o.zone = .battlefield → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false)
    (hcP : ∀ o ∈ (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc.c.ps.s.g.objs,
      o.p.id = k.1 → o.zone = .battlefield → o.p.isCreature = true ∧ o.p.hasType SB.CT.battle = false) :
    onBfId (dnFC X (gstep R ctr cpy dest tgt legal X a s i)).cc.c.ps.s.g k.1 = true ∧
    onBfId (purgeFC R (dnFC X (gstep R ctr cpy dest tgt legal X a s i))).cc.c.ps.s.g k.1 = true := by
  have h0 := gstep_pass_key R ctr cpy dest tgt legal X a s i hg hi hd hb k hz I (fun c => hI _) hpres hsafe hk
  have h1 := dnFC_key X _ k hdn h0
  have h2 := purgeFC_key R _ k hz hl I hI hpresR hsafe h1
  exact ⟨onBfId_of_key _ k hz hcD h1, onBfId_of_key _ k hz hcP h2⟩

end CR.HookResolve
