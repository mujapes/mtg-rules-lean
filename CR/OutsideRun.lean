import CR.DelsRun
import CR.OutsideGame
import CR.GameMain
set_option linter.deprecated false
/-!
# GAPS 284: over whole games the outside-the-game zone only shrinks (400.11c)

OR s s' : the cards outside the game in s' are a sublist of those in s (none added, none
changed, order kept). Every step of the loop keeps OR: effects by OutsideGame.run_outside_sub
(only EffI.fromOut takes a card out), every other step leaves Game.outside alone. Same layout
as DelsRun (GAPS 303). Main theorem `lrun_or` and `outside_never_grows`.
-/
namespace CR.OutsideRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK

def OR (s s' : WG) : Prop := s'.g.outside.Sublist s.g.outside

theorem OR.same {s s' : WG} (h : s'.g.outside = s.g.outside) : OR s s' := by
  unfold OR; rw [h]; exact .refl _

theorem OR.after {a b c : WG} (h2 : OR b c) (h1 : OR a b) : OR a c := List.Sublist.trans h2 h1

theorem OR.mid {a a' b b' : WG} (h : OR a' b') (e3 : b.g.outside = b'.g.outside)
    (e1 : a'.g.outside = a.g.outside) : OR a b := by
  unfold OR at *; rw [e3, ← e1]; exact h

theorem tapAll_out : ∀ (g : Game) (l : List Nat), (tapAll g l).outside = g.outside
  | _, [] => rfl
  | g, i :: is => by show (tapAll (setTap g i true) is).outside = _; rw [tapAll_out, setTap_out]

theorem step_out (g : Game) : (Gm.step g).outside = g.outside := by unfold Gm.step; split <;> rfl

theorem drawC_sub (X : RCtx) (ap : Nat) (g : Game) : (drawC X ap g).outside.Sublist g.outside := by
  unfold drawC; split
  · exact run_outside_sub _ g
  · unfold drawG; split <;> exact .refl _

theorem foldl_out {α : Type} (f : Game → α → Game) (hf : ∀ g a, (f g a).outside = g.outside) :
    ∀ (l : List α) (g : Game), (l.foldl f g).outside = g.outside
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_out f hf l, hf]

theorem primR_out (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).outside = g.outside := by
  unfold primR; split
  · rfl
  · exact prim_out _ _ _

theorem damageStepR_out (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).outside = g.outside :=
  foldl_out _ (fun h a => primR_out _ _ _ h _) _ g

theorem discG_out (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : (discG R pl ids g).outside = g.outside := by
  have h1 : (discardTo R pl ids g).outside = g.outside :=
    foldl_out _ (fun h i => by split; exact run_outside_eq (disc1 pl i) h (fun x => x); rfl) ids g
  unfold discG; dsimp only; split
  · exact h1
  · exact h1

theorem dropC_out (c : CS) : (dropC c).ps.s.g.outside = c.ps.s.g.outside := by
  show (c.ps.s.g.fcast.foldl dropOne c.ps.s.g).outside = _
  exact foldl_out _ (fun g f => by unfold dropOne; split; rfl; split; rfl; split; rfl; rfl) _ _

syntax "gout" : tactic
macro_rules | `(tactic| gout) => `(tactic| first | rfl | (split <;> gout) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack,
    moveStackObj, counterWG, attachT, attachG_out, attachPG_out, runPrims_out, moveFirst_out, moveBf_out, setTap_out,
    putOnto_out, step_out, tapAll_out, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_out, discG_out] <;> gout))

macro "or_rfl" : tactic => `(tactic| (apply OR.same; gout))
macro "or_by " t:term : tactic => `(tactic| (apply OR.mid ($t) <;> gout))

/-! ## the window, resolution, priority -/

theorem wstepL_or (abil) (s : WG) : OR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact OR.same (step_out _)
  · or_rfl

theorem window_or (abil) (k a : Nat) (s : WG) : OR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => OR s t)
    (fun t ht => (wstepL_or abil t).after ht) s (by or_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_or (abil pre) (cc : CC) : OR cc.c.ps.s (trigC abil pre cc).c.ps.s := by or_rfl

theorem begT_or (abil p) (s : WG) : OR s (begT abil p s) := by or_rfl

theorem auraRes_or (ts ok x) (s : WG) : OR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> or_rfl

theorem resolveTop_or (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s))
    (k a : Nat) (s : WG) : OR s (resolveTop abil eff k a s) := by
  unfold resolveTop; split
  · or_rfl
  · exact (window_or _ _ _ _).after ((hE _ _).after (OR.same rfl))

theorem gpass_or (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, OR s (eff x s)) (p : PS) :
    OR p.s (gpass t abil eff p).s := by
  unfold gpass; split
  · or_rfl
  · split
    · or_rfl
    · or_by resolveTop_or abil eff hE _ _ _

theorem leaveStack_or (s : WG) (t : Nat) (z : Zone) : OR s (leaveStack s t z) := by or_rfl

theorem copyWG_or (s : WG) (t : Nat) (c : Option Nat) : OR s (copyWG s t c) := by
  unfold copyWG; split <;> or_rfl

theorem effOf_or (tbl : (Nat × Nat) → EffI) (x) (s : WG) : OR s (effOf tbl x s) := run_outside_sub (tbl x) s.g

theorem effC_or (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : OR s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_or _ x s
  · refine OR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_or _ x s); or_rfl

theorem effCC_or (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    OR s (effCC tbl x s) := by
  unfold effCC; split
  · or_by effC_or _ x s
  · exact (copyWG_or _ _ _).after (effC_or _ x s)

theorem effF_or (tbl dest) (x) (s : WG) : OR s (effF tbl dest x s) := by
  unfold effF; split
  · exact (leaveStack_or _ _ _).after (effCC_or tbl x s)
  · or_by effCC_or tbl x s

theorem effT0_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · or_rfl
    · split
      · exact leaveStack_or _ _ _
      · obtain ⟨st, e, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; or_rfl
  split
  · exact (auraRes_or _ _ _ _).after (effF_or _ dest x s)
  · split <;> or_rfl

theorem effT_or (tbl dest tgt legal) (x) (s : WG) : OR s (effT tbl dest tgt legal x s) :=
  effT0_or tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem cast_or (cost sorc mp) (c : CS) (pl i : Nat) : OR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold Gm.cast
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split <;> or_rfl

theorem activate_or (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : OR c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold activate
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  or_rfl

theorem activateMana_or (mab paying) (c : CS) (pl src k : Nat) :
    OR c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold activateMana
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  split; · or_rfl
  or_rfl

theorem move_or (R : Rules) (m : Move) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => or_by cast_or _ _ _ c pl i
  | act pl src k cs => or_by activate_or _ _ c pl src k cs
  | mana pl src k paying => or_by activateMana_or _ _ c pl src k
  | pass => or_by gpass_or _ _ _ (fun x s => effOf_or R.eff x s) c.ps

theorem tmove_or (R : Rules) (m : TMove) (c : CS) : OR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => or_by move_or R m c
  | check k active => or_by window_or R.abil k active _
  | _ => or_rfl

theorem wardPay_out (R : Rules) (c : CS) : (wardPay R c).ps.s.g.outside = c.ps.s.g.outside := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.outside = c.ps.s.g.outside
    exact hc.pres (fun g => g.outside = c.ps.s.g.outside) (fun e g he hg => by
      rw [run_outside_eq e g (by rcases he with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id)]; exact hg) rfl

theorem tmoveT_or (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    OR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : OR c.ps.s (wardPay R c).ps.s := OR.same (wardPay_out R c)
    exact (gpass_or _ _ _ (fun x s => effT_or _ dest tgt legal x s) (wardPay R c).ps).after hw
  · or_by tmove_or R _ c

theorem tplayT_or (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), OR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by or_rfl
  | m :: ms, c => (tplayT_or R ctr cpy dest tgt legal ms _).after (tmoveT_or R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    OR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show OR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_or R ctr cpy dest tgt legal m s.c
    cases m <;> or_by this
  | block dp B => or_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> or_rfl
  | band _ _ => or_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    or_by tmoveT_or R ctr cpy dest tgt legal (.attack ap _) s.c
  | draw ap =>
    show OR s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_or _ _ _ _).after (drawC_sub X ap s.c.ps.s.g)
  | fight dp asg => simp only [CMove.apply0]; split <;> or_rfl

/-- the combat loop keeps OR (no delayed trigger returns) -/
theorem cplay_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), OR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by or_rfl
  | m :: ms, s => (cplay_or R X ctr cpy dest tgt legal ms _).after (cmove_or R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_or (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : OR s (entW R X p s) := by
  refine (begT_or _ _ _).after ?_
  show OR s (entW0 R X p s)
  unfold entW0; split
  · exact (window_or _ _ _ _).after (drawC_sub X p.active s.g)
  · split <;> or_rfl

theorem advStepX_or (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : OR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · or_rfl
  · or_by entW_or R X _ _

theorem settleC_or (R : Rules) (c : CS) : OR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · or_rfl
  · or_by window_or R.abil _ _ _

theorem landC_or (R : Rules) (c : CS) (pl i : Nat) : OR c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · or_rfl
  · split <;> or_rfl

theorem fcstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  have hcm : ∀ (R' : Rules) tg' (m : CMove), OR s.cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m s.cc).c.ps.s :=
    fun R' tg' m => (cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) ((cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) (cmove_or R' X ctr cpy dest tg' legal m s.cc))))))
  have hg : ∀ (R' : Rules) tg' (m : CMove) (cc : CC), OR cc.c.ps.s (fcAct R' ctr cpy dest tg' legal X s.pos.active m cc).c.ps.s :=
    fun R' tg' m cc => (cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) ((cmove_or R' X ctr cpy dest tg' legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) (cmove_or R' X ctr cpy dest tg' legal m cc))))))
  unfold fcstep; dsimp only
  split
  · split
    · unfold discStep; split
      · or_by cmove_or R X ctr cpy dest tgt legal _ _
      · or_rfl
    · apply OR.after _ (advStepX_or R _ a (fsOf s))
      all_goals (try or_by settleC_or R _)
  · split
    · split
      · or_rfl
      · rename_i mv tg _
        have hp : OR s.cc.c.ps.s (preAct s (actTg (tgtC s tgt) tg) mv).cc.c.ps.s := by unfold preAct; split <;> or_rfl
        exact (hg _ _ _ _).after hp
    · split; or_by hcm _ _ _; or_rfl
    · split; or_by hcm _ _ _; or_rfl
    · split; or_by hcm _ _ _; or_rfl
    · split
      · apply OR.after _ (landC_or R s.cc.c _ _)
        all_goals (try or_by cmove_or R X ctr cpy dest tgt legal _ _)
      · or_rfl
    · split; or_by hcm _ _ _; or_rfl
    · or_rfl
    · or_by cmove_or R X ctr cpy dest tgt legal _ _
    · or_by cmove_or R X ctr cpy dest tgt legal _ _
    · split
      · or_rfl
      · split
        · or_by hcm _ _ _
        · or_rfl
    · or_by hcm _ _ _

/-- whole games in the rules' turn order keep OR -/
theorem fcrun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (fcrun_or R X ctr cpy dest tgt legal a is _).after (fcstep_or R X ctr cpy dest tgt legal a s i)

theorem gstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · or_rfl
  · split
    · or_by fcstep_or R X ctr cpy dest tgt legal a s _
    · or_by fcstep_or R X ctr cpy dest tgt legal a s _

theorem grun_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (grun_or R X ctr cpy dest tgt legal a is _).after (gstep_or R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_or (pl : Nat) (s : WG) : OR s (purge pl s) := by or_rfl

theorem purgeFold_or : ∀ (l : List Nat) (s : WG),
    OR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by or_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_or ps _).after ?_
    split <;> or_rfl

theorem purgeAll_or (s : WG) : OR s (purgeAll s) := purgeFold_or _ s

theorem purgeFC_or (R : Rules) (s : FC) : OR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_or R (pcs s)).after (purgeAll_or s.cc.c.ps.s)

theorem annFC_or (R ctr cpy dest tgt legal X) (s : FC) :
    OR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · or_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => OR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_or _ X ctr cpy dest _ legal _ _).after ((trigC_or _ _ _).after (OR.after (OR.same rfl) h)))
      annFuel s.cc (by or_rfl)

theorem lstep_or (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    OR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · or_rfl
  · split
    · apply (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after _)
      exact OR.mid (cmove_or R X ctr cpy dest tgt legal _ _) rfl (dropC_out _)
    · exact (annFC_or R ctr cpy dest tgt legal X _).after ((purgeFC_or R _).after (gstep_or R X ctr cpy dest tgt legal a s i))

/-- MAIN THEOREM: over whole games with players leaving, for any inputs and any cards, the
delayed triggers at the end were there at the start or are new (uid ≥ the start counter) -/
theorem lrun_or (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), OR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by or_rfl
  | i :: is, s => (lrun_or R ctr cpy dest tgt legal X a is _).after (lstep_or R X ctr cpy dest tgt legal a s i)


/-- MAIN (GAPS 284, 400.11c over whole games): whatever happens in a game (any inputs, cards,
choices, players leaving), the cards outside the game at the end are a sublist of those at the
start: nothing is ever added to or changed outside the game; cards only leave it, and only by
an effect that explicitly brings them in (EffI.fromOut, OutsideGame.run_outside_eq) -/
theorem outside_never_grows (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) :
    (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.outside.Sublist s.cc.c.ps.s.g.outside :=
  lrun_or R ctr cpy dest tgt legal X a is s

/-- a card outside the game at the end was there, unchanged, at the start -/
theorem outside_card_was_there (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC) (c : GO)
    (h : c ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.outside) : c ∈ s.cc.c.ps.s.g.outside :=
  (outside_never_grows R ctr cpy dest tgt legal X a is s).subset h

/-! ## GAPS 284 residual: no object of the game is ever in zone .outside

Effects naming .outside as destination (leave/first/move, a spell's dest) are refused (400.11b:
cards in the game stay in it; own call in HOLES-FILLED.md), so Valid₅ (part of the whole-game
invariant GameOK) states that every object in Game.objs is in a zone other than .outside: the
only cards outside the game are those in Game.outside. -/

/-- from any state satisfying the whole-game invariant, every input sequence keeps every object
of the game out of zone .outside -/
theorem never_in_outside_ok (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (is : List FIn) (s : FC) (h : GameOK R.table.n s) :
    ∀ o ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.objs, o.zone ≠ .outside :=
  fun o ho => ((lrun_ok R hR X hX ctr cpy dest tgt legal a is s h).1.1.2.1.2.1 o ho).2

/-- MAIN (GAPS 284): from a fresh game, whatever the inputs, no object of the game is ever in
zone .outside -/
theorem never_in_outside (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx) (hX : RCtxOK R.table.n X)
    (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s) (is : List FIn) :
    ∀ o ∈ (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s.g.objs, o.zone ≠ .outside :=
  never_in_outside_ok R hR X hX ctr cpy dest tgt legal a is s (fresh_ok _ s hs)

end CR.OutsideRun
