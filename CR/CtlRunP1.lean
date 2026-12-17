import CR.OutsideRun
import CR.Assimilate
set_option linter.deprecated false
-- part 1 of CR.CtlRun (lines 14-140 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.CtlRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK


theorem prim_ctl (src : Nat) (g : Game) (p : Prim) : (prim src g p).ctleffs = g.ctleffs :=
  (Lib.prim_gkeeps src g p).ctleffs

theorem runPrims_ctl (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).ctleffs = g.ctleffs :=
  fun ps g => (Lib.runPrims_gkeeps src ps g).ctleffs

theorem moveBf_ctl (g : Game) (t : Nat) (z : Zone) : (moveBf g t z).ctleffs = g.ctleffs :=
  (Lib.moveBf_gkeeps g t z).ctleffs

theorem moveFirst_ctl (q : GO → Bool) (z : Zone) (g : Game) : (moveFirst q z g).ctleffs = g.ctleffs :=
  (Lib.moveFirst_gkeeps q z g).ctleffs

theorem setTap_ctl (g : Game) (t : Nat) (on : Bool) : (setTap g t on).ctleffs = g.ctleffs :=
  (Lib.setTap_gkeeps g t on).ctleffs

theorem attachG_ctl (g : Game) (a t : Nat) : (attachG g a t).ctleffs = g.ctleffs :=
  (Lib.attachG_gkeeps g a t).ctleffs

theorem attachPG_ctl (g : Game) (a q : Nat) : (attachPG g a q).ctleffs = g.ctleffs :=
  (Lib.attachPG_gkeeps g a q).ctleffs

theorem putOnto_ctl (g : Game) (t h : Nat) : (putOnto g t h).ctleffs = g.ctleffs :=
  (Lib.putOnto_gkeeps g t h).ctleffs

theorem bringOut_ctl (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : (bringOut g pl q z).ctleffs = g.ctleffs := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e] <;> rfl

/-- 613.1b: an effect never removes a control record; only EffI.control adds one -/
theorem run_ctl_sub : ∀ (e : EffI) (g : Game), ∀ x ∈ g.ctleffs, x ∈ (e.run g).ctleffs
  | .prims src ps, g, x, h => by show x ∈ (runPrims src g ps).ctleffs; rw [runPrims_ctl]; exact h
  | .primsK src ps, g, x, h => by rw [(primsK_dk src ps g).ctleffs]; exact h
  | .leave t z, g, x, h => by simp only [EffI.run, StickerClock.renewMoved]; split; exact h; rw [moveBf_ctl]; exact h
  | .token p, g, x, h => h
  | .tokenOf pk, g, x, h => by revert h; simp only [EffI.run]; split <;> exact id
  | .prepareCopy source profile, g, x, h => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simpa only [EffI.run, same] using h
  | .offerCopy player source, g, x, h => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩ <;>
        simpa only [EffI.run, same] using h
  | .emblem _, g, x, h => h
  | .first q z, g, x, h => by simp only [EffI.run, StickerClock.renewSelected]; split; exact h; rw [entZ_ctleffs, moveFirst_ctl]; exact h
  | .move t z, g, x, h => by simp only [EffI.run, StickerClock.renewMoved]; split; exact h; rw [entZ_ctleffs, moveFirst_ctl]; exact h
  | .tap t on, g, x, h => by show x ∈ (setTap g t on).ctleffs; rw [setTap_ctl]; exact h
  | .control t pl, g, x, h => by simp only [EffI.run]; split; exact h; exact List.mem_append_left _ h
  | .animate t, g, x, h => h
  | .typeC _ _ _ _ _ _ _ _, g, x, h => h
  | .fromOut pl q z, g, x, h => by show x ∈ (bringOut g pl q z).ctleffs; rw [bringOut_ctl]; exact h
  | .joinAtk _ _ _, g, x, h => h
  | .desig t d on, g, x, h => h
  | .destroy t rz, g, x, h => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · exact h
      · rw [show (StickerClock.renewMoved g (moveBf g t z)).ctleffs = _ from moveBf_ctl g t z]; exact h
  | .sacrifice t rz, g, x, h => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact h
      · rw [show (StickerClock.renewMoved g (moveBf g t z)).ctleffs = _ from moveBf_ctl g t z]; exact h
  | .book f hf, g, x, h => by show x ∈ (f g).ctleffs; rw [hf.ctl g]; exact h
  | .gen f b _ hb, g, x, h => by show x ∈ (genRun f b g).ctleffs; rw [(genRun_frame f b hb g).2.2.2]; exact h
  | .lose _, _, x, h => h
  | .delay _ _ _ _ _, g, x, h => h
  | .attach a t, g, x, h => by show x ∈ (attachG g a t).ctleffs; rw [attachG_ctl]; exact h
  | .attachP a q, g, x, h => by show x ∈ (attachPG g a q).ctleffs; rw [attachPG_ctl]; exact h
  | .putOnto t h', g, x, h => by show x ∈ (putOnto g t h').ctleffs; rw [putOnto_ctl]; exact h
  | .putOntoC t, g, x, h => by show x ∈ (putOnto g t _).ctleffs; rw [putOnto_ctl]; exact h
  | .under e pl, g, x, h => by simp only [EffI.run]; split; exact h; show x ∈ (onObj (e.run g) g.fresh _).ctleffs; exact run_ctl_sub e g x h
  | .bind e k, g, x, h => run_ctl_sub (k g.fresh) (e.run g) x (run_ctl_sub e g x h)
  | .seq a b, g, x, h => run_ctl_sub b (a.run g) x (run_ctl_sub a g x h)
  | .bottom _ _, g, x, h => h
  | .arrange _ _ _ _ _, g, x, h => h
  | .draw _, g, x, h => by simp only [EffI.run, drawEvG]; split; exact h; split; rw [moveFirst_ctl]; exact h; exact h
  | .choose pl k imp d n f o, g, x, h => run_ctl_sub (o (pickC g pl k imp d n f)) g x h
  | .look r k, g, x, h => run_ctl_sub (k (r g)) g x h
  | .lookToken r k, g, x, h => run_ctl_sub (k (r g)) g x h

/-- the effect contains a control-changing instruction -/
def HasCtl : EffI → Prop
  | .control _ _ => True
  | .under e _ => HasCtl e
  | .bind e k => HasCtl e ∨ ∃ n, HasCtl (k n)
  | .seq a b => HasCtl a ∨ HasCtl b
  | .choose _ _ _ _ _ _ o => ∃ i, HasCtl (o i)
  | .look r k => ∃ i, HasCtl (k i)
  | .lookToken r k => ∃ i, HasCtl (k i)
  | _ => False

theorem run_ctl_eq : ∀ (e : EffI) (g : Game), ¬ HasCtl e → (e.run g).ctleffs = g.ctleffs
  | .prims src ps, g, _ => runPrims_ctl src ps g
  | .primsK src ps, g, _ => (primsK_dk src ps g).ctleffs
  | .leave t z, g, _ => by simp only [EffI.run]; split; rfl; exact moveBf_ctl _ _ _
  | .token p, g, _ => rfl
  | .tokenOf pk, g, _ => by simp only [EffI.run]; split <;> rfl
  | .prepareCopy source profile, g, _ => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simp only [EffI.run, same]
  | .offerCopy player source, g, _ => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩ <;>
        simp only [EffI.run, same]
  | .emblem _, g, _ => rfl
  | .first q z, g, _ => by simp only [EffI.run, StickerClock.renewSelected]; split; rfl; exact (entZ_ctleffs _ _ _).trans (moveFirst_ctl _ _ _)
  | .move t z, g, _ => by simp only [EffI.run]; split; rfl; exact (entZ_ctleffs _ _ _).trans (moveFirst_ctl _ _ _)
  | .tap t on, g, _ => setTap_ctl g t on
  | .control t pl, g, h => absurd trivial h
  | .animate t, g, _ => rfl
  | .typeC _ _ _ _ _ _ _ _, g, _ => rfl
  | .fromOut pl q z, g, _ => bringOut_ctl g pl q z
  | .joinAtk _ _ _, g, _ => rfl
  | .desig t d on, g, _ => rfl
  | .destroy t rz, g, _ => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_ctl _ _ _
  | .sacrifice t rz, g, _ => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_ctl _ _ _
  | .book f hf, g, _ => hf.ctl g
  | .gen f b _ hb, g, _ => (genRun_frame f b hb g).2.2.2
  | .lose _, _, _ => rfl
  | .delay _ _ _ _ _, g, _ => rfl
  | .attach a t, g, _ => attachG_ctl g a t
  | .attachP a q, g, _ => attachPG_ctl g a q
  | .putOnto t h, g, _ => putOnto_ctl g t h
  | .putOntoC t, g, _ => putOnto_ctl g t _
  | .under e pl, g, h => by simp only [EffI.run]; split; rfl; exact run_ctl_eq e g h
  | .bind e k, g, h => by
      show ((k g.fresh).run (e.run g)).ctleffs = _
      rw [run_ctl_eq (k g.fresh) _ (fun h' => h (.inr ⟨_, h'⟩)), run_ctl_eq e g (fun h' => h (.inl h'))]
  | .seq a b, g, h => by
      show (b.run (a.run g)).ctleffs = _
      rw [run_ctl_eq b _ (fun h' => h (.inr h')), run_ctl_eq a g (fun h' => h (.inl h'))]
  | .bottom _ _, g, _ => rfl
  | .arrange _ _ _ _ _, g, _ => rfl
  | .draw _, g, _ => by simp only [EffI.run]; split; rfl; split; exact moveFirst_ctl _ _ _; rfl
  | .choose pl k imp d n f o, g, h => run_ctl_eq (o (pickC g pl k imp d n f)) g (fun h' => h ⟨_, h'⟩)
  | .look r k, g, h => run_ctl_eq (k (r g)) g (fun h' => h ⟨_, h'⟩)
  | .lookToken r k, g, h => run_ctl_eq (k (r g)) g (fun h' => h ⟨_, h'⟩)

/-- R33: a duration that never ends by itself: not "until end of turn" (514.2) and not "for as long as" (611.2b, which
ends when its condition fails, e.g. when the permanent phases out, 702.26f) -/
def _root_.CR.Gm.DDur.lasting : DDur → Bool
  | .eot => false
  | .while _ => false
  | _ => true

theorem _root_.CR.Gm.DDur.lasting_eot (d : DDur) (h : d.lasting = true) : d.isEot = false := by cases d <;> simp_all [DDur.lasting, DDur.isEot]

/-- every lasting (not until-end-of-turn, not for-as-long-as) control effect of s is still in s' -/
def OR (s s' : WG) : Prop := ∀ e ∈ s.g.ctleffs, e.2.2.lasting = true → e ∈ s'.g.ctleffs

theorem OR.same {s s' : WG} (h : s'.g.ctleffs = s.g.ctleffs) : OR s s' := by
  intro e he _; rw [h]; exact he

theorem OR.of_keeps {s t : WG} (h : Lib.Keeps s t) : OR s t := OR.same h.ctleffs

theorem OR.after {a b c : WG} (h2 : OR b c) (h1 : OR a b) : OR a c :=
  fun e he hl => h2 e (h1 e he hl) hl

theorem OR.mid {a a' b b' : WG} (h : OR a' b') (e3 : b.g.ctleffs = b'.g.ctleffs)
    (e1 : a'.g.ctleffs = a.g.ctleffs) : OR a b := by
  intro e he hl; rw [e3]; exact h e (by rw [e1]; exact he) hl

theorem OR.mid2 {a a' b b' : WG} (h : OR a' b') (e3 : b.g.ctleffs = b'.g.ctleffs) (h1 : OR a a') : OR a b := by
  intro e he hl; rw [e3]; exact h e (h1 e he hl) hl

theorem OR.sub {s s' : WG} (h : ∀ e ∈ s.g.ctleffs, e ∈ s'.g.ctleffs) : OR s s' := fun e he _ => h e he

theorem tapAll_ctl : ∀ (g : Game) (l : List Nat), (tapAll g l).ctleffs = g.ctleffs :=
  fun g l => (Lib.tapAll_gkeeps g l).ctleffs

theorem step_ctl (g : Game) : (Gm.step g).ctleffs = g.ctleffs := by unfold Gm.step; split <;> rfl

theorem drawC_ctl (X : RCtx) (ap : Nat) (g : Game) : ∀ x ∈ g.ctleffs, x ∈ (drawC X ap g).ctleffs := by
  intro x hx; unfold drawC; split
  · exact run_ctl_sub _ g x hx
  · unfold drawG; split <;> exact hx

end CR.CtlRun
