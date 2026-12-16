import CR.HookKeepP3
set_option linter.deprecated false
/-!
# R60 (GAPS 340): HK frame, stage 2 (player moves)

Gm.cast, activateMana, gpassPrepared and Move.apply keep the hooks (entH, entJ equal; ext 23 prefix-extended)
when every effect-table entry satisfies HKD. General: all Rules, all states.
-/
namespace CR.HookKeepP4
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep CR.HookKeepP1 CR.HookKeepP2
open CR.FcastRun

macro "hk_rfl" : tactic => `(tactic| first | exact HK.refl _ | exact XE.hk ⟨rfl, rfl, rfl⟩)

theorem gpass_hk (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, WK s (eff x s)) (p : PS) :
    WK p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · hk_rfl
  · split
    · hk_rfl
    · exact resolveTop_hk abil eff hE _ _ _

theorem cast_hk (cost sorc mp) (c : CS) (pl i : Nat) : WK c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · hk_rfl
  split; · hk_rfl
  split; · hk_rfl
  split
  · hk_rfl
  · apply XE.hk
    refine ⟨rfl, rfl, ?_⟩
    exact StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)

theorem activateMana_hk (mab paying) (c : CS) (pl src k : Nat) :
    WK c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · hk_rfl
  split; · hk_rfl
  split; · hk_rfl
  split; · hk_rfl
  split; · hk_rfl
  show HK _ (if _ then _ else _); split
  · exact (setTap_xe _ _ _).hk
  · exact HK.refl _

theorem tapAll_xe : ∀ (l : List Nat) (g : Game), XE g (tapAll g l)
  | [], _ => XE.refl _
  | i :: is, g => (setTap_xe g i true).trans (tapAll_xe is _)

theorem loyG_xe (g : Game) (src : Nat) (l : Option Int) : XE g (loyG g src l) := by
  cases l with
  | none => exact XE.refl _
  | some n =>
    simp only [loyG]
    split
    · exact ⟨rfl, rfl, stampSpecialCounter_ext_other _ src KwSneak.sneakTgtTag .loyalty (by decide)⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem sacSelf_xe (g : Game) (src : Nat) (b : Bool) : XE g (sacSelf g src b) := by
  cases b
  · exact XE.refl _
  · simp only [sacSelf]; split
    · exact XE.refl _
    · split
      · exact XE.refl _
      · exact (moveBf_xe _ _ _).trans ⟨rfl, rfl, rfl⟩

theorem sacAll_xe (g : Game) (l : List Nat) : XE g (sacAll g l) :=
  foldl_xe _ (fun g i => sacSelf_xe g i true) _ _

theorem exhMark_xe (g : Game) (pl src k : Nat) (b : Bool) : XE g (exhMark g pl src k b) := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

theorem xPay_xe (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) : XE g (xPay a pl src cs g) := by
  obtain ⟨f, e, _⟩ := xPay_shape a pl src cs g; rw [e]; exact ⟨rfl, rfl, rfl⟩

theorem activate_hk (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    WK c.ps.s (activate abil m c pl src k cs).ps.s := by
  refine activate_ind abil m c pl src k cs (fun c' => WK c.ps.s c'.ps.s) (HK.refl _) ?_ ?_
  · rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    · exact HK.refl _
    · exact (selfCost_ind (XE c.ps.s.g) _ _ _ _ (XE.refl _) (fun z => by
          rcases moveActivationSource_cases c.ps.s.g (selfQ a pl src) z with same | moved | ⟨o, _, _, entered⟩
          · rw [same, recordDiscard_same]; exact XE.refl _
          · rw [moved]
            have keep := moveFirst_xe (selfQ a pl src) z c.ps.s.g
            exact ⟨keep.h, keep.j, by
              simpa [recordDiscard, recordDiscardAt, discardReceiptTag, KwSneak.sneakTgtTag, revealActivationDiscard] using keep.x⟩
          · rw [entered]
            refine ⟨rfl, rfl, ?_⟩
            show (recordDiscard _ (finishActivationEntry _ _ (toBf (activationEntryInput _ _) _)) _ _).ext 23 = _
            simp [recordDiscard, recordDiscardAt, discardReceiptTag, finishActivationEntry,
              activationEntryInput, entTag, lsTag, toBf, battlefieldEntryExt, battlefieldEntryTag,
              entryCounterPlacerTag, entryCounterExt, counterStampTag, KwSneak.sneakTgtTag])
        (show XE _ (revealForecast _ _) from ⟨rfl,rfl,rfl⟩)).hk
  intro a g0 p' hq
  obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
  have h0 : XE c.ps.s.g (if a.tapC then setTap { c.ps.s.g with pctr := f } src true
      else if a.untapC then setTap { c.ps.s.g with pctr := f } src false else { c.ps.s.g with pctr := f }) := by
    have : XE c.ps.s.g { c.ps.s.g with pctr := f } := ⟨rfl, rfl, rfl⟩
    split
    · exact this.trans (setTap_xe _ _ _)
    · split
      · exact this.trans (setTap_xe _ _ _)
      · exact this
  apply XE.hk
  show XE _ (xPay a pl src cs _)
  refine XE.trans ?_ (xPay_xe a pl src cs _)
  refine XE.trans ?_ ((show ∀ g', XE g' (crewRec g' src a cs) from fun _ => ⟨rfl, rfl, rfl⟩) _)
  refine XE.trans ?_ (exhMark_xe _ _ _ _ _)
  refine XE.trans ?_ (sacAll_xe _ _)
  refine XE.trans ?_ (sacSelf_xe _ _ _)
  refine XE.trans ?_ (loyG_xe _ _ _)
  exact h0.trans (tapAll_xe _ _)

theorem retBf_xe (g : Game) (src : Nat) : XE g (retBf g src) := by
  show XE g (match findBf g src with | none => g | some _ => dropTok (moveBf g src .hand))
  cases findBf g src
  · exact XE.refl _
  · exact (moveBf_xe _ _ _).trans ⟨rfl, rfl, rfl⟩

theorem xsCast_hk (R : Rules) (pl : Nat) (c c' : CS) (h : WK c.ps.s c'.ps.s) : WK c.ps.s (xsCast R pl c c').ps.s := by
  refine xsCast_cases (fun c'' => WK c.ps.s c''.ps.s) R pl c c' h ?_
  intro l r e
  refine h.trans (XE.hk ?_)
  show XE _ (exileCastCosts pl c.ps.s.g.fresh (retAll (sacAll c'.ps.s.g l) r) e)
  unfold exileCastCosts
  refine XE.trans ?_ (show XE (exGy pl (retAll (sacAll c'.ps.s.g l) r) e) _ from ⟨rfl, rfl, rfl⟩)
  show XE _ (exGy pl _ e)
  refine XE.trans ?_ (foldl_xe _ (fun g i => moveFirst_xe _ _ g) _ _)
  exact (sacAll_xe _ _).trans (foldl_xe _ retBf_xe _ _)

theorem move_hk (R : Rules) (hR : ∀ y, HKD (R.eff y)) (m : Move) (c : CS) : WK c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i =>
    rw [Move.apply_cast]; split
    · exact HK.refl _
    · exact xsCast_hk _ _ _ _ (cast_hk _ _ _ c pl i)
  | act pl src k cs => exact activate_hk _ _ c pl src k cs
  | mana pl src k paying => exact activateMana_hk _ _ c pl src k
  | pass => exact gpass_hk _ _ _ (fun x s => effOf_hk R.eff hR x s) c.ps

end CR.HookKeepP4
