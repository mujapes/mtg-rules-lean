import CR.HookKeep
import CR.FcastRunP1
set_option linter.deprecated false
/-!
# R59 (GAPS 340): HK frame, stage 1 (board operations and EffI.run)

XE g g': entH, entJ and the sneak extension rows unchanged (stronger than HK). Every board operation keeps
XE by computation; an effect keeps HK when its card-data parts (EffI.book f, EffI.gen's b) do: HKD.
General: all games, all arguments.
-/
namespace CR.HookKeepP1
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.HookKeep

structure XE (g g' : Game) : Prop where
  h : g'.entH = g.entH
  j : g'.entJ = g.entJ
  x : g'.ext KwSneak.sneakTgtTag = g.ext KwSneak.sneakTgtTag

theorem XE.refl (g : Game) : XE g g := ⟨rfl, rfl, rfl⟩
theorem XE.trans {a b c : Game} (h1 : XE a b) (h2 : XE b c) : XE a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3⟩
theorem XE.hk {g g' : Game} (h : XE g g') : HK g g' := ⟨h.1, h.2, h.3 ▸ List.prefix_refl _⟩

theorem foldl_xe {α : Type} (f : Game → α → Game) (hf : ∀ g a, XE g (f g a)) :
    ∀ (l : List α) (g : Game), XE g (l.foldl f g)
  | [], g => XE.refl g
  | a :: l, g => (hf g a).trans (foldl_xe f hf l (f g a))

theorem prim_xe (src : Nat) (g : Game) (p : Prim) : XE g (prim src g p) := by
  cases p <;> simp only [prim] <;> (try split) <;> refine ⟨?_, ?_, ?_⟩ <;> first
  | rfl
  | exact stampCounterKind_ext_other _ _ _ _ (by decide)
  | exact stampSpecialCounter_ext_other _ _ _ _ (by decide)
  | simp

theorem runPrims_xe (src : Nat) (ps : List Prim) (g : Game) : XE g (runPrims src g ps) :=
  foldl_xe _ (prim_xe src) ps g

theorem moveBf_xe (g : Game) (t : Nat) (z : Zone) : XE g (moveBf g t z) := by
  unfold moveBf; split
  · exact XE.refl _
  · refine ⟨rfl, rfl, ?_⟩
    split <;> simp [descentExt, descentTag, KwSneak.sneakTgtTag]

theorem moveFirst_xe (q : GO → Bool) (z : Zone) (g : Game) : XE g (moveFirst q z g) := by
  unfold moveFirst; split
  · exact XE.refl _
  · refine ⟨rfl, rfl, ?_⟩
    unfold finishFirstMove
    split <;> simp [descentExt, descentTag, KwSneak.sneakTgtTag]

theorem entZ_xe (z : Zone) (g0 g : Game) : XE g (entZ z g0 g) := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] <;> exact ⟨rfl, rfl, rfl⟩

theorem setTap_xe (g : Game) (t : Nat) (on : Bool) : XE g (setTap g t on) := by
  unfold setTap; split
  · exact XE.refl _
  · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem attachStamped_hk (g : Game) (a : Nat) (f : GO → GO) :
    HK g (attachStamped g a f) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [attachStamped, StickerClock.renew, KwSneak.sneakTgtTag, StickerTrace.tag]

private theorem renewMoved_hk (before moved : Game) :
    HK moved (StickerClock.renewMoved before moved) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [StickerClock.renewMoved_ext_other _ _ _ (show KwSneak.sneakTgtTag ≠ StickerTrace.tag by decide)]
  exact List.prefix_refl _

theorem attachG_hk (g : Game) (a t : Nat) : HK g (attachG g a t) := by
  rcases attachG_cases g a t with e | e <;> rw [e]
  · exact HK.refl _
  · exact attachStamped_hk _ _ _

theorem attachPG_hk (g : Game) (a q : Nat) : HK g (attachPG g a q) := by
  rcases attachPG_cases g a q with e | e <;> rw [e]
  · exact HK.refl _
  · exact attachStamped_hk _ _ _

theorem mvBf_xe (g : Game) (t : Nat) : XE g (mvBf g t) := by
  rcases mvBf_cases g t with e | e <;> rw [e]
  all_goals first | exact moveFirst_xe _ _ _ | exact (moveFirst_xe _ _ _).trans ⟨rfl, rfl, rfl⟩

theorem putOnto_hk (g : Game) (t h : Nat) : HK g (putOnto g t h) := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact HK.refl _
  · exact (mvBf_xe _ _).hk
  · exact (mvBf_xe _ _).hk.trans (attachG_hk _ _ _)

theorem bringOut_xe (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : XE g (bringOut g pl q z) := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]
  · exact XE.refl _
  · refine ⟨rfl, rfl, ?_⟩
    unfold finishOutsideEntry
    split <;> simp [descentExt, descentTag, KwSneak.sneakTgtTag]

/-- card data condition: the bookkeeping parts of an effect keep HK -/
def HKD : EffI → Prop
  | .book f _ => ∀ g, HK g (f g)
  | .gen _ b _ _ => ∀ g, HK g (b g)
  | .lose _ => True
  | .under e _ => HKD e
  | .bind e k => HKD e ∧ ∀ n, HKD (k n)
  | .seq a b => HKD a ∧ HKD b
  | .choose _ _ _ _ _ _ o => ∀ i, HKD (o i)
  | .look r k => ∀ i, HKD (k i)
  | .lookToken r k => ∀ i, HKD (k i)
  | _ => True

theorem gainFromDamage_hk (src : Nat) (g : Game) (pl n : Nat) : HK g (gainFromDamage src g pl n) := by
  simp only [gainFromDamage]; split
  · unfold ReplGame.wbG; split
    · exact HK.refl _
    · refine ⟨rfl, rfl, ?_⟩
      simp [ReplGame.rTag, KwSneak.sneakTgtTag, List.prefix_refl]
  · exact (prim_xe _ _ _).hk

theorem damagePlayer_hk (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    HK g (damagePlayer src g pl n cmb) := by
  simp only [damagePlayer]; split
  · simp only [damageWithoutLifeLoss, cdmRec_eq, ReplGame.wbG]; split
    · exact XE.hk ⟨rfl, rfl, rfl⟩
    · refine ⟨rfl, rfl, ?_⟩
      simp [ReplGame.rTag, KwSneak.sneakTgtTag, List.prefix_refl]
  · exact (prim_xe _ _ _).hk

theorem primD_hk (sp : SB.Perm) (src : Nat) (g : Game) (q : Prim) : HK g (primD sp src g q) := by
  have hp := fun g q => prim_xe src g q
  cases q with
  | dmg t n =>
    simp only [primD]; split
    · exact HK.refl _
    · have keeps : HK g (damageObject sp src t n g) := by
        unfold damageObject damageObjectBook
        split
        · exact XE.hk ⟨rfl, rfl, rfl⟩
        · split
          · exact XE.hk ⟨rfl, rfl, stampSpecialCounter_ext_other _ t KwSneak.sneakTgtTag .minus (by decide)⟩
          · exact XE.hk ⟨rfl, rfl, rfl⟩
      split
      · exact keeps.trans (gainFromDamage_hk _ _ _ _)
      · exact keeps
  | dmgPl pl n cmb =>
    simp only [primD]; split
    · exact HK.refl _
    · have h1 : HK g (if sp.has Flag.infect then
          (infectDamagePlayer src g pl n cmb)
          else damagePlayer src g pl n cmb) := by
        split
        · unfold infectDamagePlayer; split
          · simp only [infectDamageWithoutPoison, ReplGame.wbG]; split
            · exact XE.hk ⟨rfl, rfl, rfl⟩
            · refine ⟨rfl, rfl, ?_⟩
              simp [ReplGame.rTag, KwSneak.sneakTgtTag, List.prefix_refl]
          · exact XE.hk ⟨rfl, rfl, stampSpecialCounter_ext_other _ _ _ _ (by decide)⟩
        · exact damagePlayer_hk _ _ _ _ _
      have toxic (g' : Game) : HK g' (toxG sp pl cmb g') := by
        unfold toxG; split
        · dsimp only
          split
          · unfold ReplGame.wbG; split
            · exact HK.refl _
            · refine ⟨rfl, rfl, ?_⟩
              simp [ReplGame.rTag, KwSneak.sneakTgtTag, List.prefix_refl]
          · exact XE.hk ⟨rfl, rfl, stampSpecialCounter_ext_other _ _ _ _ (by decide)⟩
        · exact HK.refl _
      have h2 := h1.trans (toxic _)
      split
      · exact h2.trans (gainFromDamage_hk _ _ _ _)
      · exact h2
  | _ => simp only [primD]; exact (hp _ _).hk

theorem primsK_hk (sp : SB.Perm) (src : Nat) : ∀ (ps : List Prim) (g : Game), HK g (ps.foldl (primD sp src) g)
  | [], g => HK.refl g
  | q :: ps, g => (primD_hk sp src g q).trans (primsK_hk sp src ps _)

/-- THEOREM: an effect keeps the entry hooks and only extends ext 23 when its card-data parts do -/
theorem run_hk : ∀ (e : EffI) (g : Game), HKD e → HK g (e.run g)
  | .prims src ps, g, _ => (runPrims_xe src ps g).hk
  | .primsK src ps, g, _ => primsK_hk (srcOf g src) src ps g
  | .leave t z, g, _ => by
      simp only [EffI.run]; split
      · exact HK.refl _
      · exact (moveBf_xe g t z).hk.trans (renewMoved_hk g _)
  | .token p, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .tokenOf pk, g, _ => by simp only [EffI.run]; split <;> exact XE.hk ⟨rfl, rfl, rfl⟩
  | .prepareCopy source profile, g, _ => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simp only [EffI.run, same] <;> exact XE.hk ⟨rfl, rfl, rfl⟩
  | .offerCopy player source, g, _ => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩ <;>
        simp only [EffI.run, same] <;> exact XE.hk ⟨rfl, rfl, rfl⟩
  | .emblem _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .draw _, g, _ => by
      simp only [EffI.run, drawEvG]; split
      · exact XE.hk ⟨rfl, rfl, rfl⟩
      split
      · exact ((moveFirst_xe _ _ _).trans ⟨rfl, rfl, rfl⟩).hk
      · exact XE.hk ⟨rfl, rfl, rfl⟩
  | .first q z, g, _ => by
      simp only [EffI.run]; split
      · exact HK.refl _
      · let query := fun o : GO => o.zone != .stack && (nbfx z o && q o)
        let first := moveFirst query z g
        let moved := entZ z g first
        have keep := ((moveFirst_xe query z g).trans (entZ_xe z g first)).hk
        refine ⟨keep.1, keep.2.1, ?_⟩
        change g.ext KwSneak.sneakTgtTag <+:
          (StickerClock.renewSelected query z g moved).ext KwSneak.sneakTgtTag
        rw [StickerClock.renewSelected_ext_other _ _ _ _ _ (by decide)]
        exact keep.2.2
  | .move t z, g, _ => by
      simp only [EffI.run]; split
      · exact HK.refl _
      · let query := fun o : GO => o.zone != .stack && (canMoveCardIn g z o && o.p.id == t)
        let first := moveFirst query z g
        let moved := entZ z g first
        have keep : HK g moved := ((moveFirst_xe query z g).trans (entZ_xe z g first)).hk
        exact keep.trans (renewMoved_hk g moved)
  | .tap t on, g, _ => (setTap_xe g t on).hk
  | .control t pl, g, _ => by simp only [EffI.run]; split; exact HK.refl _; exact XE.hk ⟨rfl, rfl, rfl⟩
  | .animate t, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .typeC _ _ _ _ _ _ _ _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .fromOut pl q z, g, _ => (bringOut_xe g pl q z).hk
  | .joinAtk _ _ _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .desig t d on, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .destroy t rz, g, _ => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact HK.refl _
      · exact XE.hk ⟨rfl, rfl, rfl⟩
      · exact (moveBf_xe g t z).hk.trans (renewMoved_hk g _)
  | .sacrifice t rz, g, _ => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact HK.refl _
      · exact (moveBf_xe g t z).hk.trans (renewMoved_hk g _)
  | .book f hf, g, h => h g
  | .gen f b _ _, g, h => h g
  | .lose _, _, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .delay _ _ _ _ _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .attach a t, g, _ => attachG_hk g a t
  | .attachP a q, g, _ => attachPG_hk g a q
  | .putOnto t h, g, _ => putOnto_hk g t h
  | .putOntoC t, g, _ => putOnto_hk g t _
  | .under e pl, g, h => by simp only [EffI.run]; split; exact HK.refl _; exact run_hk e g h
  | .bind e k, g, h => (run_hk e g h.1).trans (run_hk (k g.fresh) (e.run g) (h.2 _))
  | .seq a b, g, h => (run_hk a g h.1).trans (run_hk b (a.run g) h.2)
  | .bottom _ _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .arrange _ _ _ _ _, g, _ => XE.hk ⟨rfl, rfl, rfl⟩
  | .choose pl k imp d n f o, g, h => run_hk (o (pickC g pl k imp d n f)) g (h _)
  | .look r k, g, h => run_hk (k (r g)) g (h _)
  | .lookToken r k, g, h => run_hk (k (r g)) g (h _)

end CR.HookKeepP1
