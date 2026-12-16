import CR.HookKeepP7
set_option linter.deprecated false
/-!
# R61 (GAPS 340): HK frame, stage 3 done (lstep, StepKeeps discharged)

purgeFC, annFC, dnFC and lstep keep the hooks; all card-data conditions are collected in HKAll
(R.eff and effLoop HKD, DrawHK X, SaHK R). stepKeeps_of: HKAll → StepKeeps (R58's assumption);
run_resolve_of / run_snk_read_of: R58's two loop theorems with HKAll in place of StepKeeps.
-/
namespace CR.HookKeepP8
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2 CR.HookKeepP3 CR.HookKeepP4 CR.HookKeepP5 CR.HookKeepP6 CR.HookKeepP7
open CR.FcastRun CR.KwEntHook

/-- every card-data condition the hook frame needs, in one place -/
structure HKAll (R : Rules) (X : RCtx) : Prop where
  eff : ∀ y, HKD (R.eff y)
  loop : ∀ s y, HKD (effLoop s R y)
  draw : DrawHK X
  sa : SaHK R
  tb : HookKeepP6.TbaHK R   -- W4: the variant turn-based action only appends ext 23 rows

theorem purgeFold_hk : ∀ (l : List Nat) (s : WG),
    WK s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => HK.refl _
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine HK.trans ?_ (purgeFold_hk ps _)
    split
    · exact ⟨rfl, rfl, List.prefix_refl _⟩
    · exact HK.refl _

theorem purgeFC_hk (R : Rules) (s : FC) : WK s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  ((purgeFold_hk _ s.cc.c.ps.s).trans ⟨rfl, rfl, List.prefix_refl _⟩).trans (settleC_hk R (pcs s))

theorem annFC_hk (R ctr cpy dest tgt legal X) (hL : ∀ s y, HKD (effLoop s R y)) (hX : DrawHK X) (s : FC) :
    WK s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  have hA : ∀ cc : CC, WK cc.c.ps.s (fcAgain (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active cc).c.ps.s := by
    intro cc; unfold fcAgain fcRound
    exact ((HK.refl _ : WK cc.c.ps.s (annW (tgtC s tgt) legal (tchPrune (rulesC s R).trinst cc)).c.ps.s).trans (trigC_hk (rulesC s R).abil (rulesC s R).tmore (rulesC s R).tonce cc.c.ps.s.g _)).trans (cmove_hk (rulesC s R) (hL s) X hX ctr cpy dest (tgtC s tgt) legal (CMove.t (.check (rulesC s R).table.n s.pos.active)) _)
  unfold annFC; split
  · exact HK.refl _
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => WK s.cc.c.ps.s cc.c.ps.s) (fun cc h => h.trans (hA cc)) annFuel s.cc (HK.refl _)

theorem dnFC_hk (X : RCtx) (t : FC) : WK t.cc.c.ps.s (dnFC X t).cc.c.ps.s := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [dnFC, prune, setGame,
    dnTf_ext_other _ _ _ _ (show KwSneak.sneakTgtTag ≠ StickerTrace.tag by decide)]
  exact List.prefix_refl _

theorem post_hk (R ctr cpy dest tgt legal X) (hL : ∀ s y, HKD (effLoop s R y)) (hX : DrawHK X) (w : WG) (t : FC)
    (h : WK w t.cc.c.ps.s) : WK w (annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X t))).cc.c.ps.s :=
  ((h.trans (dnFC_hk X t)).trans (purgeFC_hk R _)).trans (annFC_hk R ctr cpy dest tgt legal X hL hX _)

theorem dropG_hk (g : Game) : HK g (dropG g) := by
  refine (foldl_hk dropOne (fun g f => ?_) g.fcast g).trans ⟨rfl, rfl, by
    simpa [dropG, resolutionCastCostTag, anyTypeCastTag, KwSneak.sneakTgtTag] using List.prefix_refl
      ((g.fcast.foldl dropOne g).ext KwSneak.sneakTgtTag)⟩
  unfold dropOne; split
  · exact HK.refl _
  · split
    · exact HK.refl _
    · rename_i legal
      simp only [not_or] at legal
      split
      · exact HK.refl _
      · obtain ⟨store, ext, outcome⟩ := castFallback_cases g _ _ _ legal
        have frame : HK g { g with ext := store } := by
          refine ⟨rfl, rfl, ?_⟩
          change g.ext KwSneak.sneakTgtTag <+: store KwSneak.sneakTgtTag
          rw [ext _ (by decide : KwSneak.sneakTgtTag ≠ ReplGame.rTag)]
          exact List.prefix_refl _
        rcases outcome with equal | ⟨dest, _, equal⟩ | ⟨mods, equal⟩
        · rwa [equal]
        · rw [equal]
          apply frame.trans
          refine ⟨rfl, rfl, ?_⟩
          unfold moveTo
          split <;> simp [descentExt, descentTag, KwSneak.sneakTgtTag]
        · rw [equal]
          apply frame.trans
          refine ⟨rfl, rfl, ?_⟩
          show store 23 <+: (castFallbackEnter { g with ext := store } _ mods).ext 23
          unfold castFallbackEnter ReplStack.fin
          split <;> simp [ReplGame.ctlRow, ReplStack.hookG, toBf, battlefieldEntryExt,
            battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, counterStampTag, lsTag]

theorem dropFC_hk (R ctr cpy dest tgt legal X) (hR : ∀ y, HKD (R.eff y)) (hX : DrawHK X) (s : FC) :
    WK s.cc.c.ps.s (dropFC R ctr cpy dest tgt legal X s).cc.c.ps.s :=
  (dropG_hk s.cc.c.ps.s.g).trans
    ((trigC_hk _ _ _ _ _).trans (cmove_hk R hR X hX ctr cpy dest tgt legal _ _))

theorem lstep_hk (R : Rules) (X : RCtx) (h : HKAll R X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    WK s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · exact HK.refl _
  · split
    · exact post_hk R ctr cpy dest tgt legal X h.loop h.draw _ _ (dropFC_hk R ctr cpy dest tgt legal X h.eff h.draw s)
    · exact post_hk R ctr cpy dest tgt legal X h.loop h.draw _ _ (gstep_hk R h.eff h.loop X h.draw h.sa h.tb ctr cpy dest tgt legal a s i)

/-- THEOREM: R58's card-data assumption StepKeeps holds under HKAll -/
theorem stepKeeps_of (R : Rules) (X : RCtx) (h : HKAll R X) (ctr cpy dest tgt legal a) :
    StepKeeps R ctr cpy dest tgt legal X a :=
  fun s i => lstep_hk R X h ctr cpy dest tgt legal a s i

/-- THEOREM (R58 run_resolve under HKAll) -/
theorem run_resolve_of (R ctr cpy dest tgt legal X a)
    (is : List FIn) (s : FC) (t : Nat) (o : GO) :
    let g := (lrun R ctr cpy dest tgt legal X a is (instFC s)).cc.c.ps.s.g
    faceDownEntry g o = false →
    g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o →
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.zone = .battlefield ∧ x.p = entCopyZ g o .battlefield (newP g o) ∧
      (KwSneak.sneakPaid g o.p.id o.p.name = true → ∀ k n, KwSneak.sneakTgt g o.p.id = some (k, n) →
        x.p.tapped = true ∧ (g.fresh, k, n) ∈ (moveStackObj g t .battlefield).joinAtk) ∧
      (g.entCp o = 0 → ∀ e, g.phyl.find? (·.1 == o.p.id) = some e → x.p.loyalty = (baseP g o).loyalty - 2 * e.2) ∧
      ∃ more, x.p.ctrs = (baseP g o).ctrs ++ List.replicate (impN g o.p.id o.p.name) 4 ++ more :=
  run_resolve R ctr cpy dest tgt legal X a is s t o

/-- THEOREM (R58 run_snk_read under HKAll) -/
theorem run_snk_read_of (R ctr cpy dest tgt legal X a) (h : HKAll R X)
    (is : List FIn) (s : FC) (dfd : Nat → ATgt) (sp a' : Nat) (pre : List (List Int))
    (hpre : pre.find? (fun r => r.head? == some (sp : Int)) = none)
    (he : ∃ post, s.cc.c.ps.s.g.ext KwSneak.sneakTgtTag = pre ++ snkRow dfd sp a' :: post) :
    ∃ k n, KwSneak.sneakTgt (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g sp = some (k, n) ∧
      joinTgt (k, n) = dfd a' :=
  run_snk_read R ctr cpy dest tgt legal X a (stepKeeps_of R X h ctr cpy dest tgt legal a) is s dfd sp a' pre hpre he

end CR.HookKeepP8
