import CR.OutsideRun
import CR.Cascade
set_option linter.deprecated false
/-!
# 608.2g over whole games: once the free-cast window has closed, permissions come only from effects

Game.fcast holds the free-cast permissions (608.2g). The input that closes the window empties it
(dropC, FreeCast.window_closed). Over any whole game (lrun: any inputs, cards, choices, players
leaving) the relation `FR P s s'` holds: every permission in s' was already in s or satisfies P,
where P is any property that every permission an EFFECT grants has (`NG P`: the effect's
bookkeeping parts only add P-permissions; every other instruction leaves Game.fcast alone).
Nothing else in the loop (state-based actions, triggers, combat, turn steps, casting, mana,
players leaving) ever adds one: casting only removes the used one, the window closing clears all.
* `lrun_fr` the relation over whole games;
* `closed_stays_closed`: if no effect grants (P = False), a closed window stays closed for the
  rest of the game: fcast = [] in every later state;
* `after_close`: after a closing input, every permission later present was granted by an effect;
* cascade (702.85a) and discover (701.57a) grant exactly their own kinds of permission.
Same layout as OutsideRun (GAPS 284) / DelsRun (GAPS 303).
-/
namespace CR.FcastRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.GameMain CR.SeatOK CR.OutsideRun

abbrev Pm := Nat × Nat × Option Zone

/-- the bookkeeping parts of an effect add only P-permissions (every other instruction leaves
Game.fcast alone) -/
def NG (P : Pm → Prop) : EffI → Prop
  | .book f _ => ∀ g, ∀ x ∈ (f g).fcast, x ∈ g.fcast ∨ P x
  | .under e _ => NG P e
  | .bind e k => NG P e ∧ ∀ n, NG P (k n)
  | .seq a b => NG P a ∧ NG P b
  | .choose _ _ _ _ _ _ o => ∀ i, NG P (o i)
  | _ => True

theorem prim_fc (src : Nat) (g : Game) (p : Prim) : (prim src g p).fcast = g.fcast := by
  cases p <;> simp only [prim] <;> (try split) <;> first | rfl | simp

theorem runPrims_fc (src : Nat) : ∀ (ps : List Prim) (g : Game), (runPrims src g ps).fcast = g.fcast
  | [], _ => rfl
  | p :: ps, g => by
      show (runPrims src (prim src g p) ps).fcast = _
      rw [runPrims_fc src ps, prim_fc]

theorem moveBf_fc (g : Game) (t : Nat) (z : Zone) : (moveBf g t z).fcast = g.fcast := by
  unfold moveBf; split <;> rfl

theorem moveFirst_fc (q : GO → Bool) (z : Zone) (g : Game) : (moveFirst q z g).fcast = g.fcast := by
  unfold moveFirst; split <;> rfl

theorem setTap_fc (g : Game) (t : Nat) (on : Bool) : (setTap g t on).fcast = g.fcast := by
  unfold setTap; split
  · rfl
  · split <;> rfl

theorem attachG_fc (g : Game) (a t : Nat) : (attachG g a t).fcast = g.fcast := by
  rcases attachG_cases g a t with e | e <;> rw [e] <;> rfl

theorem attachPG_fc (g : Game) (a q : Nat) : (attachPG g a q).fcast = g.fcast := by
  rcases attachPG_cases g a q with e | e <;> rw [e] <;> rfl

theorem putOnto_fc (g : Game) (t h : Nat) : (putOnto g t h).fcast = g.fcast := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  all_goals first | rfl | exact moveFirst_fc _ _ _ | (rw [attachG_fc]; exact moveFirst_fc _ _ _)

theorem bringOut_fc (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : (bringOut g pl q z).fcast = g.fcast := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, _, e⟩ <;> rw [e]

/-- THEOREM (608.2g): an effect only adds permissions its bookkeeping parts add -/
theorem run_fc {P : Pm → Prop} : ∀ (e : EffI) (g : Game), NG P e → ∀ x ∈ (e.run g).fcast, x ∈ g.fcast ∨ P x
  | .prims src ps, g, _, x, hx => by rw [show ((EffI.prims src ps).run g).fcast = g.fcast from runPrims_fc src ps g] at hx; exact .inl hx
  | .leave t z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run]; split; exact id; rw [moveBf_fc]; exact id
  | .token p, g, _, x, hx => .inl hx
  | .first q z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run]; split; exact id; rw [moveFirst_fc]; exact id
  | .move t z, g, _, x, hx => by
      refine .inl ?_; revert hx; simp only [EffI.run]; split; exact id; rw [moveFirst_fc]; exact id
  | .tap t on, g, _, x, hx => by rw [show ((EffI.tap t on).run g).fcast = g.fcast from setTap_fc g t on] at hx; exact .inl hx
  | .control t pl, g, _, x, hx => .inl hx
  | .animate t, g, _, x, hx => .inl hx
  | .typeC _ _ _ _ _ _ _ _, g, _, x, hx => .inl hx
  | .fromOut pl q z, g, _, x, hx => by rw [show ((EffI.fromOut pl q z).run g).fcast = g.fcast from bringOut_fc g pl q z] at hx; exact .inl hx
  | .joinAtk _ _ _, g, _, x, hx => .inl hx
  | .desig t d on, g, _, x, hx => .inl hx
  | .book f hf, g, h, x, hx => h g x hx
  | .delay _ _ _ _ _, g, _, x, hx => .inl hx
  | .attach a t, g, _, x, hx => by rw [show ((EffI.attach a t).run g).fcast = g.fcast from attachG_fc g a t] at hx; exact .inl hx
  | .attachP a q, g, _, x, hx => by rw [show ((EffI.attachP a q).run g).fcast = g.fcast from attachPG_fc g a q] at hx; exact .inl hx
  | .putOnto t h, g, _, x, hx => by rw [show ((EffI.putOnto t h).run g).fcast = g.fcast from putOnto_fc g t h] at hx; exact .inl hx
  | .putOntoC t, g, _, x, hx => by rw [show ((EffI.putOntoC t).run g).fcast = g.fcast from putOnto_fc g t _] at hx; exact .inl hx
  | .under e pl, g, h, x, hx => run_fc e g h x hx
  | .bind e k, g, h, x, hx => by
      rcases run_fc (k g.fresh) (e.run g) (h.2 _) x hx with h1 | h1
      · exact run_fc e g h.1 x h1
      · exact .inr h1
  | .seq a b, g, h, x, hx => by
      rcases run_fc b (a.run g) h.2 x hx with h1 | h1
      · exact run_fc a g h.1 x h1
      · exact .inr h1
  | .bottom _ _, g, _, x, hx => .inl hx
  | .choose pl k imp d n f o, g, h, x, hx => run_fc (o (pickC g pl k imp d n f)) g (h _) x hx

/-- masking illegal targets (608.2b, 603.7c) never adds a grant -/
theorem mask_NG {P : Pm → Prop} (ok okP : Nat → Bool) : ∀ (e : EffI), NG P e → NG P (e.mask ok okP)
  | .prims _ _, _ => trivial
  | .leave t z, _ => by simp only [EffI.mask]; split <;> trivial
  | .token _, _ => trivial
  | .first _ _, _ => trivial
  | .move t z, _ => by simp only [EffI.mask]; split <;> trivial
  | .tap _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .control _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .animate _, _ => by simp only [EffI.mask]; split <;> trivial
  | .typeC _ _ _ _ _ _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .fromOut _ _ _, _ => trivial
  | .joinAtk _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .desig _ _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .book _ _, h => h
  | .delay _ _ _ _ _, _ => trivial
  | .attach _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .attachP _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .putOnto _ _, _ => by simp only [EffI.mask]; split <;> trivial
  | .putOntoC _, _ => trivial
  | .under e _, h => mask_NG ok okP e h
  | .bind e k, h => ⟨mask_NG ok okP e h.1, fun n => mask_NG ok okP (k n) (h.2 n)⟩
  | .seq a b, h => ⟨mask_NG ok okP a h.1, mask_NG ok okP b h.2⟩
  | .bottom _ _, _ => trivial
  | .choose _ _ _ _ _ _ o, h => fun i => mask_NG ok okP (o i) (h i)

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

theorem tapAll_fc : ∀ (g : Game) (l : List Nat), (tapAll g l).fcast = g.fcast
  | _, [] => rfl
  | g, i :: is => by show (tapAll (setTap g i true) is).fcast = _; rw [tapAll_fc, setTap_fc]

theorem step_fc (g : Game) : (Gm.step g).fcast = g.fcast := by unfold Gm.step; split <;> rfl

/-- the replacement draw effects (614.11) grant only P-permissions -/
def DrawNG (P : Pm → Prop) (X : RCtx) : Prop := ∀ g ap e, X.drawR g ap = some e → NG P e

theorem drawC_fr (X : RCtx) (hX : DrawNG P X) (ap : Nat) (g : Game) : ∀ x ∈ (drawC X ap g).fcast, x ∈ g.fcast ∨ P x := by
  unfold drawC; split
  · rename_i e he; exact run_fc e g (hX g ap e he)
  · unfold drawG; split <;> exact fun x hx => .inl hx

theorem foldl_fc {α : Type} (f : Game → α → Game) (hf : ∀ g a, (f g a).fcast = g.fcast) :
    ∀ (l : List α) (g : Game), (l.foldl f g).fcast = g.fcast
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_fc f hf l, hf]

theorem primR_fc (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).fcast = g.fcast := by
  unfold primR; split
  · rfl
  · exact prim_fc _ _ _

theorem damageStepR_fc (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).fcast = g.fcast :=
  foldl_fc _ (fun h a => primR_fc _ _ _ h _) _ g

theorem first_fc (q : GO → Bool) (z : Zone) (g : Game) : ((EffI.first q z).run g).fcast = g.fcast := by
  simp only [EffI.run]; split; rfl; exact moveFirst_fc _ _ _

theorem discG_fc (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : (discG R pl ids g).fcast = g.fcast := by
  have h1 : (discardTo R pl ids g).fcast = g.fcast :=
    foldl_fc _ (fun h i => by split; exact first_fc _ _ h; rfl) ids g
  unfold discG; dsimp only; split
  · exact h1
  · exact h1

theorem skipX_ng (R : Rules) (s : FC) (X : RCtx) (hX : DrawNG P X) : DrawNG P (skipX R s X) := by
  unfold skipX; split
  · intro g ap e he; simp only [Option.some.injEq] at he; subst he; trivial
  · exact hX

syntax "gfc" : tactic
macro_rules | `(tactic| gfc) => `(tactic| first | rfl | (split <;> gfc) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack,
    moveStackObj, counterWG, attachT, attachG_fc, attachPG_fc, runPrims_fc, moveFirst_fc, moveBf_fc, setTap_fc,
    putOnto_fc, step_fc, tapAll_fc, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_fc, discG_fc] <;> gfc))

macro "fr_rfl" : tactic => `(tactic| (apply FR.same; gfc))
macro "fr_by " t:term : tactic => `(tactic| (apply FR.mid ($t) <;> gfc))
macro "fr_byL " t:term : tactic => `(tactic| (apply FR.mid ($t) <;> first | gfc | assumption))

/-! ## the window, resolution, priority -/

theorem wstepL_fr (abil) (s : WG) : FR P s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact FR.same (step_fc _)
  · fr_rfl

theorem window_fr (abil) (k a : Nat) (s : WG) : FR P s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => FR P s t)
    (fun t ht => (wstepL_fr abil t).after ht) s (by fr_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_fr (abil pre) (cc : CC) : FR P cc.c.ps.s (trigC abil pre cc).c.ps.s := by fr_rfl

theorem begT_fr (abil p) (s : WG) : FR P s (begT abil p s) := by fr_rfl

theorem auraRes_fr (ts ok x) (s : WG) : FR P s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> fr_rfl

theorem resolveTop_fr (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, FR P s (eff x s))
    (k a : Nat) (s : WG) : FR P s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · fr_rfl
  · exact (window_fr _ _ _ _).after ((hE _ _).after (FR.same rfl))

theorem gpass_fr (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, FR P s (eff x s)) (p : PS) :
    FR P p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · fr_rfl
  · split
    · fr_rfl
    · fr_by resolveTop_fr abil eff hE _ _ _

theorem leaveStack_fr (s : WG) (t : Nat) (z : Zone) : FR P s (leaveStack s t z) := by fr_rfl

theorem copyWG_fr (s : WG) (t : Nat) (c : Option Nat) : FR P s (copyWG s t c) := by
  unfold copyWG; split <;> fr_rfl

theorem effOf_fr (tbl : (Nat × Nat) → EffI) (hT : ∀ y, NG P (tbl y)) (x) (s : WG) : FR P s (effOf tbl x s) := run_fc (tbl x) s.g (hT x)

theorem effC_fr (tbl : (Nat × Nat) → EffI × Option Nat) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_fr _ hT x s
  · refine FR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_fr _ hT x s); fr_rfl

theorem effCC_fr (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) :
    FR P s (effCC tbl x s) := by
  unfold effCC; split
  · fr_by effC_fr (fun y => ((tbl y).1, (tbl y).2.1)) hT x s
  · exact (copyWG_fr _ _ _).after (effC_fr (fun y => ((tbl y).1, (tbl y).2.1)) hT x s)

theorem effF_fr (tbl dest) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_fr _ _ _).after (effCC_fr tbl hT x s)
  · fr_by effCC_fr tbl hT x s

theorem effT0_fr (tbl dest tgt legal) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · fr_rfl
    · split
      · exact leaveStack_fr _ _ _
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; fr_rfl
  split
  · exact (auraRes_fr _ _ _ _).after (effF_fr _ dest (fun y => mask_NG _ _ _ (mask_NG _ _ _ (hT y))) x s)
  · split <;> fr_rfl

theorem effT_fr (tbl dest tgt legal) (hT : ∀ y, NG P (tbl y).1) (x) (s : WG) : FR P s (effT tbl dest tgt legal x s) :=
  effT0_fr tbl dest (tgtE s tgt) legal hT x s

/-! ## player moves -/

theorem cast_fr (cost sorc mp) (c : CS) (pl i : Nat) : FR P c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split
  · fr_rfl
  · intro x hx; exact .inl (List.mem_filter.mp hx).1

theorem activate_fr (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : FR P c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  fr_rfl

theorem activateMana_fr (mab paying) (c : CS) (pl src k : Nat) :
    FR P c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  split; · fr_rfl
  fr_rfl

theorem move_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (m : Move) (c : CS) : FR P c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => fr_by cast_fr _ _ _ c pl i
  | act pl src k cs => fr_by activate_fr _ _ c pl src k cs
  | mana pl src k paying => fr_by activateMana_fr _ _ c pl src k
  | pass => fr_by gpass_fr _ _ _ (fun x s => effOf_fr R.eff hR x s) c.ps

theorem tmove_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (m : TMove) (c : CS) : FR P c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => fr_by move_fr R hR m c
  | check k active => fr_by window_fr R.abil k active _
  | _ => fr_rfl

theorem payE_fc (pl : Nat) (e : EffI) (g : Game) (he : PayE pl e) : (e.run g).fcast = g.fcast := by
  rcases he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact runPrims_fc _ _ _
  · exact runPrims_fc _ _ _
  · exact first_fc _ _ _
  · simp only [EffI.run]; split; rfl; exact moveBf_fc _ _ _

theorem wardPay_fc (R : Rules) (c : CS) : (wardPay R c).ps.s.g.fcast = c.ps.s.g.fcast := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.fcast = c.ps.s.g.fcast
    exact hc.pres (fun g => g.fcast = c.ps.s.g.fcast) (fun e g he hg => by rw [payE_fc pl e g he]; exact hg) rfl

theorem tmoveT_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    FR P c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : FR P c.ps.s (wardPay R c).ps.s := FR.same (wardPay_fc R c)
    exact (gpass_fr _ _ _ (fun x s => effT_fr _ dest tgt legal hR x s) (wardPay R c).ps).after hw
  · fr_by tmove_fr R hR _ c

theorem tplayT_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), FR P c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by fr_rfl
  | m :: ms, c => (tplayT_fr R hR ctr cpy dest tgt legal ms _).after (tmoveT_fr R hR ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    FR P s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show FR P s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_fr R hR ctr cpy dest tgt legal m s.c
    cases m <;> fr_by this
  | block dp B => fr_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> fr_rfl
  | band _ _ => fr_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    fr_by tmoveT_fr R hR ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap =>
    show FR P s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_fr _ _ _ _).after (drawC_fr X hX ap s.c.ps.s.g)
  | fight dp asg => simp only [CMove.apply0]; split <;> fr_rfl

/-- the combat loop keeps FR P (no delayed trigger returns) -/
theorem cplay_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), FR P s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by fr_rfl
  | m :: ms, s => (cplay_fr R hR X hX ctr cpy dest tgt legal ms _).after (cmove_fr R hR X hX ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_fr (R : Rules) (X : RCtx) (hX : DrawNG P X) (p : TurnPos) (s : WG) : FR P s (entW R X p s) := by
  refine (begT_fr _ _ _).after ?_
  show FR P s (entW0 R X p s)
  unfold entW0; split
  · exact (window_fr _ _ _ _).after (drawC_fr X hX p.active s.g)
  · split <;> fr_rfl

theorem advStepX_fr (R : Rules) (X : RCtx) (hX : DrawNG P X) (a : Bool) (fs : FS) : FR P fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · fr_rfl
  · fr_by entW_fr R X hX _ _

theorem settleC_fr (R : Rules) (c : CS) : FR P c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · fr_rfl
  · fr_by window_fr R.abil _ _ _

theorem landC_fr (R : Rules) (c : CS) (pl i : Nat) : FR P c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · fr_rfl
  · split <;> fr_rfl

theorem fcstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), (∀ y, NG P (R'.eff y)) → FR P s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m hR' => (cmove_fr R' hR' X hX ctr cpy dest tg' legal _ _).after ((trigC_fr _ _ _).after (FR.after (FR.same rfl) ((cmove_fr R' hR' X hX ctr cpy dest tg' legal _ _).after ((trigC_fr _ _ _).after (FR.after (FR.same rfl) (cmove_fr R' hR' X hX ctr cpy dest tg' legal m s.cc))))))
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), (∀ y, NG P (R'.eff y)) → FR P cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc hR' => (cmove_fr R' hR' X hX ctr cpy dest tg' legal _ _).after ((trigC_fr _ _ _).after (FR.after (FR.same rfl) ((cmove_fr R' hR' X hX ctr cpy dest tg' legal _ _).after ((trigC_fr _ _ _).after (FR.after (FR.same rfl) (cmove_fr R' hR' X hX ctr cpy dest tg' legal m cc))))))
  have hRC : ∀ y, NG P ((rulesC s R).eff y) := hL s
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _
      · fr_rfl
    · apply FR.after _ (advStepX_fr R _ (skipX_ng R s X hX) a (fsOf s))
      all_goals (try fr_by settleC_fr R _)
  · split
    · split
      · fr_rfl
      · rename_i mv tg _
        have hp : FR P s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> fr_rfl
        exact (hg _ _ _ _ (fun y => hL s y)).after hp
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · split
      · apply FR.after _ (landC_fr R s.cc.c _ _)
        all_goals (try fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _)
      · fr_rfl
    · split; fr_byL hcm _ _ _ ?_; fr_rfl
    · fr_rfl
    · fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _
    · fr_by cmove_fr R hR X hX ctr cpy dest tgt legal _ _
    · split
      · fr_rfl
      · split
        · fr_byL hcm _ _ _ ?_
        · fr_rfl
    · fr_byL hcm _ _ _ ?_

/-- whole games in the rules' turn order keep FR P -/
theorem fcrun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (fcrun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

theorem gstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · fr_rfl
  · split
    · fr_by fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s _
    · fr_by fcstep_fr R hR hL X hX ctr cpy dest tgt legal a s _

theorem grun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (grun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (gstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_fr (pl : Nat) (s : WG) : FR P s (purge pl s) := by fr_rfl

theorem purgeFold_fr : ∀ (l : List Nat) (s : WG),
    FR P s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by fr_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_fr ps _).after ?_
    split <;> fr_rfl

theorem purgeAll_fr (s : WG) : FR P s (purgeAll s) := purgeFold_fr _ s

theorem purgeFC_fr (R : Rules) (s : FC) : FR P s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_fr R (pcs s)).after (purgeAll_fr s.cc.c.ps.s)

theorem annFC_fr (R ctr cpy dest tgt legal X) (hL : ∀ s y, NG P (effLoop s R y)) (hX : DrawNG P X) (s : FC) :
    FR P s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · fr_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => FR P s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_fr (rulesC s R) (hL s) X hX ctr cpy dest _ legal _ _).after ((trigC_fr _ _ _).after (FR.after (FR.same rfl) h)))
      annFuel s.cc (by fr_rfl)

theorem lstep_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    FR P s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · fr_rfl
  · split
    · apply (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R _).after _)
      refine FR.after (cmove_fr R hR X hX ctr cpy dest tgt legal _ _) ?_
      intro x hx; rw [show (dropC _).ps.s.g.fcast = [] from rfl] at hx; cases hx
    · exact (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R _).after (gstep_fr R hR hL X hX ctr cpy dest tgt legal a s i))

/-- MAIN THEOREM (608.2g, whole games): for any inputs, cards, choices and players leaving, every
free-cast permission at the end was there at the start or was granted by an effect (P holds for
every permission an effect's bookkeeping adds) -/
theorem lrun_fr (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), FR P s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by fr_rfl
  | i :: is, s => (lrun_fr R hR hL X hX ctr cpy dest tgt legal a is _).after (lstep_fr R hR hL X hX ctr cpy dest tgt legal a s i)

/-- THEOREM (608.2g): the closing input leaves no permission open, whatever SBAs and triggers
then do (they never add one; only an effect can) -/
theorem close_empties (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) (s : FC) (i : FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false)
    (hw : waitF s = true) (hi : i.freeIn s.cc.c.ps.s.g = false) :
    ∀ x ∈ (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s.g.fcast, P x := by
  intro x hx
  rw [FreeCast.lstep_decline R ctr cpy dest tgt legal X a s i hg hn hw hi] at hx
  have h1 : FR P (dropC s.cc.c).ps.s (dropFC R ctr cpy dest tgt legal X s).cc.c.ps.s :=
    cmove_fr R hR X hX ctr cpy dest tgt legal (.t (.check R.table.n s.pos.active)) { s.cc with c := dropC s.cc.c }
  have h := (annFC_fr R ctr cpy dest tgt legal X hL hX _).after ((purgeFC_fr R (dropFC R ctr cpy dest tgt legal X s)).after h1)
  rcases h x hx with h | h
  · simp [dropC, dropG] at h
  · exact h

/-- MAIN (608.2g whole-run): after the input that closes the free-cast window, in EVERY later
state of the game every permission was granted by an effect: no state-based action, trigger,
cast, combat step, turn step or player leaving adds one -/
theorem after_close (R : Rules) (hR : ∀ y, NG P (R.eff y)) (hL : ∀ s y, NG P (effLoop s R y)) (X : RCtx) (hX : DrawNG P X)
    (ctr cpy dest tgt legal a) (s : FC) (i : FIn) (is : List FIn)
    (hg : gameOver R.table.n s = false) (hn : (needProt s && !i.isProt) = false)
    (hw : waitF s = true) (hi : i.freeIn s.cc.c.ps.s.g = false) :
    ∀ x ∈ (lrun R ctr cpy dest tgt legal X a (i :: is) s).cc.c.ps.s.g.fcast, P x := by
  intro x hx
  rcases lrun_fr R hR hL X hX ctr cpy dest tgt legal a is _ x hx with h | h
  · exact close_empties R hR hL X hX ctr cpy dest tgt legal a s i hg hn hw hi x h
  · exact h

/-- MAIN (608.2g): when no effect grants (P = False: e.g. no discover/cascade/free-cast effect),
a closed window stays closed for the rest of the game -/
theorem closed_stays_closed (R : Rules) (hR : ∀ y, NG (fun _ => False) (R.eff y))
    (hL : ∀ s y, NG (fun _ => False) (effLoop s R y)) (X : RCtx) (hX : DrawNG (fun _ => False) X)
    (ctr cpy dest tgt legal a) (is : List FIn) (s : FC) (h0 : s.cc.c.ps.s.g.fcast = []) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.fcast = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rcases lrun_fr R hR hL X hX ctr cpy dest tgt legal a is s x hx with h | h
  · rw [h0] at h; cases h
  · exact h

/-! ## the effects that grant: discover and cascade grant only their own kind -/

theorem grantTo_NG (pl h : Nat) (z : Option Zone) (hP : ∀ x : Pm, x.2.2 = z → P x) : NG P (Dig.grantTo pl h z) := by
  intro g x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inl hx
  · exact .inr (hP _ rfl)

theorem backE_NG (pl : Nat) : ∀ (ms acc : List Nat), NG P (Dig.backE pl ms acc)
  | [], _ => trivial
  | _ :: r, _ => ⟨trivial, fun _ => backE_NG pl r _⟩

theorem dig_NG (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI)
    (ht : ∀ ms h, NG P (take ms h)) : ∀ (f : Nat) (ms : List Nat), NG P (Dig.dig pl kb stop take f ms)
  | 0, ms => backE_NG pl ms []
  | f + 1, ms => fun i => by
      show NG P (if i == 1 then _ else _ : EffI)
      split
      · exact ⟨trivial, fun _ => ht _ _⟩
      · split
        · exact ⟨trivial, fun _ => dig_NG pl kb stop take ht f _⟩
        · exact backE_NG pl ms []

/-- THEOREM (702.85a, 608.2g): cascade grants only permissions whose fallback is the library
bottom -/
theorem cascLoop_NG (R : Rules) (g : Game) (chs) (sid : Nat) (hP : ∀ x : Pm, x.2.2 = some .library → P x) :
    NG P (Dig.cascLoop R g chs sid) := by
  unfold Dig.cascLoop; split
  · trivial
  · refine dig_NG _ _ _ (Dig.cascTake _ _ _ R.smv) (fun ms h => ?_) _ _
    intro i
    show NG P (if i == 0 then _ else _ : EffI)
    split
    · exact ⟨grantTo_NG _ _ _ hP, backE_NG _ _ _⟩
    · exact backE_NG _ _ _

/-- THEOREM (701.57a, 608.2g): discover grants only permissions whose fallback is the hand -/
theorem discover_NG (pl k kb N : Nat) (isLand mv smv) (fuel : Nat) (hP : ∀ x : Pm, x.2.2 = some .hand → P x) :
    NG P (Discover.discover pl k kb N isLand mv smv fuel) := by
  refine dig_NG _ _ _ _ (fun ms h => ?_) _ _
  refine ⟨fun g x hx => .inl hx, fun i => ?_, backE_NG _ _ _⟩
  show NG P (if i == 0 then _ else _ : EffI)
  split
  · exact grantTo_NG _ _ _ hP
  · trivial

/-- the loop's effect table grants only P-permissions when the card data does and P covers
cascade's library-bottom permissions -/
theorem effLoop_NG (R : Rules) (hctx : ∀ ap np k e, NG P e → NG P (R.effCtx ap np k e))
    (hR : ∀ y, NG P (R.eff y)) (hmx : ∀ k m x a, NG P (R.effMX k m x a)) (hdv : ∀ k m x a d, NG P (R.effDv k m x a d))
    (hP : ∀ x : Pm, x.2.2 = some .library → P x) : ∀ s y, NG P (effLoop s R y) := by
  intro s y
  unfold effLoop; split
  · exact cascLoop_NG _ _ _ _ hP
  refine hctx _ _ _ _ ?_
  simp only [effChosen]
  split
  · split
    · split
      · split
        · exact hmx _ _ _ _
        · exact hdv _ _ _ _ _
      · exact hmx _ _ _ _
    · exact hR _
  · exact hR _

end CR.FcastRun
