import CR.HookKeepP1
import CR.FcastRunP2
set_option linter.deprecated false
/-!
# R59 (GAPS 340): HK frame, stage 1 (stack objects, resolution, effect tables)

WK s s' := HK s.g s'.g. moveStackObj only rekeys ext 20 (R56), so it keeps HK; the window, the
resolution of the top object and the effect-table runners effF / effT keep HK when every table
entry satisfies HKD. General: all states, all tables.
-/
namespace CR.HookKeepP2
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1
open CR.FcastRun (step_fc)

abbrev WK (s s' : WG) : Prop := HK s.g s'.g

macro "wk_rfl" : tactic => `(tactic| exact XE.hk ⟨rfl, rfl, rfl⟩)

theorem moveStackObj_hk (g : Game) (t : Nat) (z : Zone) : HK g (moveStackObj g t z) := by
  unfold moveStackObj; split
  · exact HK.refl _
  · refine ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
    split
    · simp [battlefieldEntryExt, battlefieldEntryTag, entryCounterPlacerTag, entryCounterExt, counterStampTag, rkX, carrySpellPrevention, carryResolvingAbilities, lsTag, ReplGame.rTag, KwSneak.sneakTgtTag]
    · split <;> simp [descentExt, descentTag, KwSneak.sneakTgtTag]

theorem outG_ext23 (g : Game) (t : Nat) (z : Zone) : (ReplStack.outG g t z).ext 23 = g.ext 23 := by
  exact ReplStack.outG_other_tag g t z 23 (by decide)

theorem leaveStack_hk (s : WG) (t : Nat) (z : Zone) : WK s (leaveStack s t z) := by
  have h1 := moveStackObj_hk (lsS s t z).g t (lsZ s t z)
  have h0 : (lsS s t z).g.ext 23 = s.g.ext 23 := outG_ext23 _ _ _
  unfold leaveStack
  obtain ⟨rows, shape, preserved⟩ := ReplStack.finishLeave_extOnly s.g t (exZ s.g t z)
    (ReplStack.outZ s.g t (exZ s.g t z)).2 (leaveRaw (lsS s t z) t (lsZ s t z)).g
  rw [shape]
  refine ⟨h1.1, h1.2.1, ?_⟩
  show s.g.ext 23 <+: rows 23
  rw [preserved 23 (by decide)]
  unfold ReplStack.fin
  split
  · show s.g.ext 23 <+: (ReplGame.ctlRow s.g.fresh ((ReplStack.outZ s.g t (exZ s.g t z)).2.ctl - 1) (leaveRaw (lsS s t z) t (lsZ s t z)).g).ext 23
    unfold ReplGame.ctlRow; simp only [show (23 : Nat) ≠ lsTag by decide, ite_false]
    rw [← h0]; exact h1.2.2
  · exact h0 ▸ h1.2.2

theorem counterWG_hk (s : WG) (t : Nat) : WK s (counterWG s t) := by
  unfold counterWG; split
  · wk_rfl
  · split
    · exact (leaveStack_hk s t .graveyard).trans (XE.hk ⟨rfl, rfl, rfl⟩)
    · exact leaveStack_hk _ _ _

/-- The SBA round preserves the sneak target ledger. -/
theorem step_hk (g : Game) : HK g (Gm.step g) := by
  unfold Gm.step; split
  · refine ⟨rfl, rfl, ?_⟩
    simp only [sbaExt, KwSneak.sneakTgtTag, StickerTrace.tag, regeneratedTag, show (23 : Nat) ≠ 80 by decide,
      show (23 : Nat) ≠ 124 by decide, show (23 : Nat) ≠ sbaGraveyardTag by decide,
      show (23 : Nat) ≠ graveyardOrderTag by decide,
      show (23 : Nat) ≠ ReplGame.attractionJunkyardTag by decide, if_false, descentExt_other _ _ _ _ _ _ (by decide : (23 : Nat) ≠ descentTag)]
    unfold ReplGame.wbG; split
    · exact List.prefix_refl _
    · simp [ReplGame.rTag, KwSneak.sneakTgtTag]
  · exact HK.refl _

theorem wstepL_hk (abil) (s : WG) : WK s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact step_hk _
  · wk_rfl

theorem window_hk (abil) (k a : Nat) (s : WG) : WK s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => WK s t)
    (fun t ht => ht.trans (wstepL_hk abil t)) s (HK.refl _)

theorem auraRes_hk (ts ok x) (s : WG) : WK s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e]
  · exact HK.refl _
  · cases t with
    | obj h => exact attachG_hk _ _ _
    | pl q => exact attachPG_hk _ _ _

theorem resolveTop_hk (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, WK s (eff x s))
    (k a : Nat) (s : WG) : WK s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · wk_rfl
  · refine HK.trans ?_ (window_hk _ _ _ _); refine HK.trans ?_ (hE _ _); wk_rfl

theorem copyWG_hk (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : WK s (copyWG s t c lastKnown) := by
  unfold copyWG
  split
  · wk_rfl
  · split
    · wk_rfl
    · exact ⟨rfl, rfl, by simp [copySpellCastExt, resolvingDelayTag, evokePaidTag, faceDownSpellCopyTag, KwSneak.sneakTgtTag]⟩

theorem effOf_hk (tbl : (Nat × Nat) → EffI) (hT : ∀ y, HKD (tbl y)) (x) (s : WG) : WK s (effOf tbl x s) :=
  run_hk (tbl x) s.g (hT x)

theorem effC_hk (tbl : (Nat × Nat) → EffI × Option Nat) (hT : ∀ y, HKD (tbl y).1) (x) (s : WG) : WK s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_hk _ hT x s
  · refine (effOf_hk _ hT x s).trans ?_; exact counterWG_hk _ _

theorem effCC_hk (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (hT : ∀ y, HKD (tbl y).1) (x) (s : WG) :
    WK s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (WK s)
      (fun t c lastKnown _ h => h.trans (copyWG_hk t _ (some c) lastKnown))
      (effC_hk (fun y => ((tbl y).1, (tbl y).2.1)) hT x s)
  · exact (effC_hk (fun y => ((tbl y).1, (tbl y).2.1)) hT x s).trans (copyWG_hk _ _ _)

theorem sxoRun_hk (s : WG) : WK s (sxoRun s) :=
  sxoRun_ind WK (fun _ => HK.refl _) (fun _ _ _ a b => a.trans b) (fun t => by
    refine ⟨rfl, rfl, ?_⟩
    rw [tfApply_ext_other _ _ (show KwSneak.sneakTgtTag ≠ StickerTrace.tag by decide)]
    exact List.prefix_refl _) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_hk _ _ _
      · refine (leaveStack_hk t q.1 .exile).trans ?_; wk_rfl
    · exact leaveStack_hk _ _ _) s

theorem effF_hk (tbl dest) (hT : ∀ y, HKD (tbl y).1) (x) (s : WG) : WK s (effF tbl dest x s) := by
  unfold effF; split
  · let post := sxoRun (effCC tbl x s)
    let destination := spellResolutionZone s.g x.1 (dest x.1)
    have keep : WK (leaveStack post x.1 destination) (resolveSpellExit s.g post x.1 (dest x.1)) := by
      obtain ⟨_, _, _, frame⟩ := resolveSpellExit_frame s.g post x.1 (dest x.1)
      rw [frame]
      simp only [WK, HK, destination, resolveSpellMove,
        if_neg (show KwSneak.sneakTgtTag ≠ adventurePlayTag by decide),
        if_neg (show KwSneak.sneakTgtTag ≠ reboundReceiptTag by decide)]
      exact ⟨rfl, rfl, List.prefix_refl _⟩
    exact ((effCC_hk tbl hT x s).trans (sxoRun_hk _)).trans
      ((leaveStack_hk post x.1 destination).trans keep)
  · exact (effCC_hk tbl hT x s).trans (sxoRun_hk _)

theorem mask_HKD (ok okP : Nat → Bool) : ∀ (e : EffI), HKD e → HKD (e.mask ok okP)
  | .prims _ _, _ => trivial
  | .primsK _ _, _ => trivial
  | .leave t z, _ => by simp only [EffI.mask]; split <;> trivial
  | .token _, _ => trivial
  | .tokenOf _, _ => trivial
  | .offerCopy _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .prepareCopy _ _, _ | .emblem _, _ => trivial
  | .first _ _, _ => trivial
  | .move t z, _ => by simp only [EffI.mask]; split <;> trivial
  | .tap _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .control _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .animate _, _ => by simp only [EffI.mask]; split <;> trivial
  | .typeC _ _ _ _ _ _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .fromOut _ _ _, _ => trivial
  | .joinAtk _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .desig _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .destroy _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .sacrifice _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .book _ _, h => h
  | .gen _ _ _ _, h => h
  | .lose _, h => h
  | .delay _ _ _ _ _, _ => trivial
  | .attach _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .attachP _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .putOnto _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .putOntoC _, _ => trivial
  | .under e _, h => mask_HKD ok okP e h
  | .bind e k, h => ⟨mask_HKD ok okP e h.1, fun n => mask_HKD ok okP (k n) (h.2 n)⟩
  | .seq a b, h => ⟨mask_HKD ok okP a h.1, mask_HKD ok okP b h.2⟩
  | .bottom _ _, _ => trivial
  | .arrange _ _ _ _ _, _ => trivial
  | .draw _, _ => trivial
  | .choose _ _ _ _ _ _ o, h => fun i => mask_HKD ok okP (o i) (h i)
  | .look r k, h => fun i => mask_HKD ok okP (k i) (h i)
  | .lookToken r k, h => fun i => mask_HKD ok okP (k i) (h i)

theorem effT0_hk (tbl dest tgt legal) (hT : ∀ y, HKD (tbl y).1) (x) (s : WG) : WK s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · wk_rfl
    · split
      · first | exact leaveStack_hk _ _ _ | exact counterWG_hk _ _
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; wk_rfl
  split
  · have safeRef (y : Nat × Nat) : HKD (refTbl s.g tbl y).1 := by
      unfold refTbl
      split
      · trivial
      · exact mask_HKD _ _ _ (hT y)
    have seeded : WK s (if isSpell x then s else curSet x (tgt x) legal s) := by
      split <;> exact XE.hk ⟨rfl, rfl, rfl⟩
    exact (seeded.trans (effF_hk _ dest (fun y => mask_HKD _ _ _ (safeRef y)) x _)).trans
      (auraRes_hk _ _ _ _)
  · split <;> first | wk_rfl | exact leaveStack_hk _ _ _ | exact counterWG_hk _ _

theorem effT_hk (tbl dest tgt legal) (hT : ∀ y, HKD (tbl y).1) (x) (s : WG) : WK s (effT tbl dest tgt legal x s) :=
  effT0_hk tbl dest (tgtE s tgt) legal hT x s

end CR.HookKeepP2
