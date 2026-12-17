import CR.OutsideRun
import CR.Cascade
set_option linter.deprecated false
-- part 1 of CR.FcastRun (lines 23-166 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.FcastRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK CR.OutsideRun


abbrev Pm := Nat × Nat × Option Zone

/-- the bookkeeping parts of an effect add only P-permissions (every other instruction leaves
Game.fcast alone) -/
def NG (P : Pm → Prop) : EffI → Prop
  | .book f _ => ∀ g, ∀ x ∈ (f g).fcast, x ∈ g.fcast ∨ P x
  | .gen _ b _ _ => ∀ g, ∀ x ∈ (b g).fcast, x ∈ g.fcast ∨ P x
  | .offerCopy player _ => ∀ (g : Game), P (player, g.fresh, none)
  | .lose _ => True
  | .under e _ => NG P e
  | .bind e k => NG P e ∧ ∀ n, NG P (k n)
  | .seq a b => NG P a ∧ NG P b
  | .choose _ _ _ _ _ _ o => ∀ i, NG P (o i)
  | .look r k => ∀ i, NG P (k i)
  | .lookToken r k => ∀ i, NG P (k i)
  | _ => True

theorem prim_fc (src : Nat) (g : Game) (p : Prim) : (prim src g p).fcast = g.fcast :=
  (Lib.prim_gkeeps src g p).fcast

theorem runPrims_fc (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).fcast = g.fcast :=
  fun ps g => (Lib.runPrims_gkeeps src ps g).fcast

theorem moveBf_fc (g : Game) (t : Nat) (z : Zone) : (moveBf g t z).fcast = g.fcast :=
  (Lib.moveBf_gkeeps g t z).fcast

theorem moveFirst_fc (q : GO → Bool) (z : Zone) (g : Game) : (moveFirst q z g).fcast = g.fcast :=
  (Lib.moveFirst_gkeeps q z g).fcast

theorem setTap_fc (g : Game) (t : Nat) (on : Bool) : (setTap g t on).fcast = g.fcast :=
  (Lib.setTap_gkeeps g t on).fcast

theorem attachG_fc (g : Game) (a t : Nat) : (attachG g a t).fcast = g.fcast :=
  (Lib.attachG_gkeeps g a t).fcast

theorem attachPG_fc (g : Game) (a q : Nat) : (attachPG g a q).fcast = g.fcast :=
  (Lib.attachPG_gkeeps g a q).fcast

theorem putOnto_fc (g : Game) (t h : Nat) : (putOnto g t h).fcast = g.fcast :=
  (Lib.putOnto_gkeeps g t h).fcast

theorem bringOut_fc (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : (bringOut g pl q z).fcast = g.fcast := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e] <;> rfl

/-- THEOREM (608.2g): an effect only adds permissions its bookkeeping parts add -/
theorem run_fc {P : Pm → Prop} : ∀ (e : EffI) (g : Game), NG P e → ∀ x ∈ (e.run g).fcast, x ∈ g.fcast ∨ P x
  | .prims src ps, g, _, x, hx => by rw [show ((EffI.prims src ps).run g).fcast = g.fcast from runPrims_fc src ps g] at hx; exact .inl hx
  | .primsK src ps, g, _, x, hx => by rw [(primsK_dk src ps g).fcast] at hx; exact .inl hx
  | .leave t z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run, StickerClock.renewMoved]; split; exact id; rw [moveBf_fc]; exact id
  | .token p, g, _, x, hx => .inl hx
  | .tokenOf pk, g, _, x, hx => by refine .inl ?_; revert hx; simp only [EffI.run]; split <;> exact id
  | .prepareCopy source profile, g, _, x, hx => by
      left
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simpa only [EffI.run, same] using hx
  | .offerCopy player source, g, safe, x, hx => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩
      · exact .inl (by simpa only [EffI.run, same] using hx)
      · simp only [EffI.run, same, List.mem_append, List.mem_singleton] at hx
        rcases hx with old | rfl
        · exact .inl old
        · exact .inr (safe g)
  | .emblem _, g, _, x, hx => .inl hx
  | .draw _, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run, drawEvG]; split; exact id; split; rw [moveFirst_fc]; exact id; exact id
  | .first q z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run, StickerClock.renewSelected]; split; exact id; rw [entZ_fcast, moveFirst_fc]; exact id
  | .move t z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run, StickerClock.renewMoved]; split; exact id; rw [entZ_fcast, moveFirst_fc]; exact id
  | .tap t on, g, _, x, hx => by rw [show ((EffI.tap t on).run g).fcast = g.fcast from setTap_fc g t on] at hx; exact .inl hx
  | .control t pl, g, _, x, hx => by revert hx; simp only [EffI.run]; split; exact .inl; exact .inl
  | .animate t, g, _, x, hx => .inl hx
  | .typeC _ _ _ _ _ _ _ _, g, _, x, hx => .inl hx
  | .fromOut pl q z, g, _, x, hx => by rw [show ((EffI.fromOut pl q z).run g).fcast = g.fcast from bringOut_fc g pl q z] at hx; exact .inl hx
  | .joinAtk _ _ _, g, _, x, hx => .inl hx
  | .desig t d on, g, _, x, hx => .inl hx
  | .destroy t rz, g, _, x, hx => by
      refine .inl ?_; revert hx
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact id
      · exact id
      · rw [show (StickerClock.renewMoved g (moveBf g t z)).fcast = _ from moveBf_fc g t z]; exact id
  | .sacrifice t rz, g, _, x, hx => by
      refine .inl ?_; revert hx
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e]
      · exact id
      · rw [show (StickerClock.renewMoved g (moveBf g t z)).fcast = _ from moveBf_fc g t z]; exact id
  | .book f hf, g, h, x, hx => h g x hx
  | .gen f b _ _, g, h, x, hx => h g x hx
  | .lose _, _, _, x, hx => .inl hx
  | .delay _ _ _ _ _, g, _, x, hx => .inl hx
  | .attach a t, g, _, x, hx => by rw [show ((EffI.attach a t).run g).fcast = g.fcast from attachG_fc g a t] at hx; exact .inl hx
  | .attachP a q, g, _, x, hx => by rw [show ((EffI.attachP a q).run g).fcast = g.fcast from attachPG_fc g a q] at hx; exact .inl hx
  | .putOnto t h, g, _, x, hx => by rw [show ((EffI.putOnto t h).run g).fcast = g.fcast from putOnto_fc g t h] at hx; exact .inl hx
  | .putOntoC t, g, _, x, hx => by rw [show ((EffI.putOntoC t).run g).fcast = g.fcast from putOnto_fc g t _] at hx; exact .inl hx
  | .under e pl, g, h, x, hx => by revert hx; simp only [EffI.run]; split; exact .inl; exact run_fc e g h x
  | .bind e k, g, h, x, hx => by
      rcases run_fc (k g.fresh) (e.run g) (h.2 _) x hx with h1 | h1
      · exact run_fc e g h.1 x h1
      · exact .inr h1
  | .seq a b, g, h, x, hx => by
      rcases run_fc b (a.run g) h.2 x hx with h1 | h1
      · exact run_fc a g h.1 x h1
      · exact .inr h1
  | .bottom _ _, g, _, x, hx => .inl hx
  | .arrange _ _ _ _ _, g, _, x, hx => .inl hx
  | .choose pl k imp d n f o, g, h, x, hx => run_fc (o (pickC g pl k imp d n f)) g (h _) x hx
  | .look r k, g, h, x, hx => run_fc (k (r g)) g (h _) x hx
  | .lookToken r k, g, h, x, hx => run_fc (k (r g)) g (h _) x hx

/-- masking illegal targets (608.2b, 603.7c) never adds a grant -/
theorem mask_NG {P : Pm → Prop} (ok okP : Nat → Bool) : ∀ (e : EffI), NG P e → NG P (e.mask ok okP)
  | .prims _ _, _ => trivial
  | .primsK _ _, _ => trivial
  | .leave t z, _ => by simp only [EffI.mask]; split <;> trivial
  | .token _, _ => trivial
  | .tokenOf _, _ => trivial
  | .offerCopy _ _, h => by simp only [EffI.mask]; split; exact h; trivial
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
  | .under e _, h => mask_NG ok okP e h
  | .bind e k, h => ⟨mask_NG ok okP e h.1, fun n => mask_NG ok okP (k n) (h.2 n)⟩
  | .seq a b, h => ⟨mask_NG ok okP a h.1, mask_NG ok okP b h.2⟩
  | .bottom _ _, _ => trivial
  | .arrange _ _ _ _ _, _ => trivial
  | .draw _, _ => trivial
  | .choose _ _ _ _ _ _ o, h => fun i => mask_NG ok okP (o i) (h i)
  | .look r k, h => fun i => mask_NG ok okP (k i) (h i)
  | .lookToken r k, h => fun i => mask_NG ok okP (k i) (h i)

variable {P : Pm → Prop}

/-- every permission in s' was in s or satisfies P -/
def FR (P : Pm → Prop) (s s' : WG) : Prop := ∀ x ∈ s'.g.fcast, x ∈ s.g.fcast ∨ P x

theorem FR.same {s s' : WG} (h : s'.g.fcast = s.g.fcast) : FR P s s' := by
  intro x hx; rw [h] at hx; exact .inl hx

theorem FR.after {a b c : WG} (h2 : FR P b c) (h1 : FR P a b) : FR P a c := by
  intro x hx
  rcases h2 x hx with h | h
  · exact h1 x h
  · exact .inr h

theorem FR.mid {a a' b b' : WG} (h : FR P a' b') (e3 : b.g.fcast = b'.g.fcast)
    (e1 : a'.g.fcast = a.g.fcast) : FR P a b := by
  intro x hx; rw [e3] at hx; rw [← e1]; exact h x hx

theorem tapAll_fc : ∀ (g : Game) (l : List Nat), (tapAll g l).fcast = g.fcast :=
  fun g l => (Lib.tapAll_gkeeps g l).fcast

theorem step_fc (g : Game) : (Gm.step g).fcast = g.fcast := by unfold Gm.step; split <;> rfl

/-- the replacement draw effects (614.11) grant only P-permissions -/
def DrawNG (P : Pm → Prop) (X : RCtx) : Prop := (∀ g ap e, X.drawR g ap = some e → NG P e) ∧ (∀ g s e, X.skThen g s = some e → NG P e)   -- R10: and the skip-then-act actions

theorem drawC_fr (X : RCtx) (hX : DrawNG P X) (ap : Nat) (g : Game) : ∀ x ∈ (drawC X ap g).fcast, x ∈ g.fcast ∨ P x := by
  unfold drawC; split
  · rename_i e he; exact run_fc e g (hX.1 g ap e he)
  · unfold drawG; split <;> exact fun x hx => .inl hx

theorem foldl_fc {α : Type} (f : Game → α → Game) (hf : ∀ g a, (f g a).fcast = g.fcast) :
    ∀ (l : List α) (g : Game), (l.foldl f g).fcast = g.fcast
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_fc f hf l, hf]

end CR.FcastRun
