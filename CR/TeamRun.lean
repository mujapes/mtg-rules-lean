import CR.DelsRun
import CR.OutsideRun
import CR.GameMain
set_option linter.deprecated false
/-!
# R106 (GAPS 373): the variant structure (teams, shared life, emperors) never changes in a game

`Game.tk` = (team, tshare, emp). Every effect keeps it (EffI.book/gen by BookOnly, R106), and so
does every loop step: `lrun_tk`, `grun_tk`, `step_tk`. Same layout as CR.OutsideRun (equality instead of sublist).
-/
namespace CR.TeamRun
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.OutsideGame CR.GameMain CR.SeatOK CR.OutsideRun

/-- the variant structure of a game: teams, shared life/poison, emperors -/
def _root_.CR.Gm.Game.tk (g : Game) : Option (Nat → Nat) × Bool × Option (Nat → Nat) := (g.team, g.tshare, g.emp)

theorem finishLeave_tk (before : Game) (spell : Nat) (destination : Zone)
    (m : ReplOne.EntM) (after : Game) :
    (ReplStack.finishLeave before spell destination m after).tk = after.tk := by
  obtain ⟨_, shape, _⟩ := ReplStack.finishLeave_extOnly before spell destination m after
  rw [shape]
  rfl

theorem tk_with {g : Game} : g.tk = (g.team, g.tshare, g.emp) := rfl

theorem prim_tk (src : Nat) (g : Game) (p : Prim) : Game.tk (prim src g p) = Game.tk g := by
  cases p <;> simp only [prim] <;> (try split) <;> (try split) <;> rfl

theorem foldl_tk {α : Type} (f : Game → α → Game) (hf : ∀ g a, Game.tk (f g a) = Game.tk g) :
    ∀ (l : List α) (g : Game), Game.tk (l.foldl f g) = Game.tk g
  | [], _ => rfl
  | a :: l, g => by rw [List.foldl_cons, foldl_tk f hf l, hf]

theorem runPrims_tk (src : Nat) (ps : List Prim) (g : Game) : Game.tk (runPrims src g ps) = Game.tk g :=
  foldl_tk _ (prim_tk src) ps g
theorem moveBf_tk (g : Game) (t : Nat) (z : Zone) : Game.tk (moveBf g t z) = Game.tk g := by unfold moveBf; split <;> rfl
theorem moveFirst_tk (q : GO → Bool) (z : Zone) (g : Game) : Game.tk (moveFirst q z g) = Game.tk g := by unfold moveFirst; split <;> rfl
theorem setTap_tk (g : Game) (t : Nat) (on : Bool) : Game.tk (setTap g t on) = Game.tk g := by
  unfold setTap; split
  · first | rfl | exact moveFirst_tk _ _ g
  · split <;> rfl
theorem tapAll_tk : ∀ (g : Game) (l : List Nat), Game.tk (tapAll g l) = Game.tk g
  | g, [] => rfl
  | g, i :: is => (tapAll_tk _ is).trans (setTap_tk g i true)
theorem attachG_tk (g : Game) (a t : Nat) : Game.tk (attachG g a t) = Game.tk g := by
  rcases attachG_cases g a t with e | e <;> rw [e] <;> rfl
theorem attachPG_tk (g : Game) (a q : Nat) : Game.tk (attachPG g a q) = Game.tk g := by
  rcases attachPG_cases g a q with e | e <;> rw [e] <;> rfl
theorem entZ_tk (z : Zone) (g0 g : Game) : Game.tk (entZ z g0 g) = Game.tk g := by
  rcases entZ_cases z g0 g with e | e <;> rw [e] <;> rfl
theorem sacSelf_tk (g : Game) (src : Nat) (b : Bool) : Game.tk (sacSelf g src b) = Game.tk g := by
  cases b
  · first | rfl | exact moveFirst_tk _ _ g
  · simp only [sacSelf]; split
    · rfl
    · split
      · rfl
      · simp only [dropCeased, moveBf]; split <;> rfl
theorem sacAll_tk : ∀ (l : List Nat) (g : Game), Game.tk (sacAll g l) = Game.tk g
  | [], _ => rfl
  | i :: l, g => (sacAll_tk l (sacSelf g i true)).trans (sacSelf_tk g i true)
theorem retBf_tk (g : Game) (src : Nat) : Game.tk (retBf g src) = Game.tk g := by
  simp only [retBf]; split
  · first | rfl | exact moveFirst_tk _ _ g
  · simp only [dropTok, moveBf]; split <;> rfl
theorem retAll_tk : ∀ (l : List Nat) (g : Game), Game.tk (retAll g l) = Game.tk g
  | [], _ => rfl
  | i :: l, g => (retAll_tk l (retBf g i)).trans (retBf_tk g i)
theorem exGy_tk (pl : Nat) : ∀ (l : List Nat) (g : Game), Game.tk (exGy pl g l) = Game.tk g
  | [], _ => rfl
  | i :: l, g => (exGy_tk pl l _).trans (by show Game.tk (moveFirst (exQ pl i) .exile g) = Game.tk g; unfold moveFirst; split <;> rfl)

theorem exileCastCosts_tk (player spell : Nat) (g : Game) (cards : List Nat) :
    (exileCastCosts player spell g cards).tk = g.tk :=
  exGy_tk player cards g
theorem bringOut_tk (g : Game) (pl : Nat) (q : GO → Bool) (z : Zone) : Game.tk (bringOut g pl q z) = Game.tk g := by
  rcases bringOut_cases g pl q z with e | ⟨c, rest, _, _, _, hr, e⟩ <;> rw [e] <;> rfl
theorem mvBf_tk (g : Game) (t : Nat) : Game.tk (mvBf g t) = Game.tk g := by
  rcases mvBf_cases g t with e | e <;> rw [e]
  · exact moveFirst_tk _ _ g
  · first | rfl | exact moveFirst_tk _ _ g
theorem putOnto_tk (g : Game) (t h : Nat) : Game.tk (putOnto g t h) = Game.tk g := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  all_goals first | rfl | exact mvBf_tk _ _ | exact (attachG_tk _ _ _).trans (mvBf_tk _ _)

theorem toxG_tk (sp : SB.Perm) (pl : Nat) (cmb : Bool) (g : Game) : (toxG sp pl cmb g).tk = g.tk := by
  unfold toxG; split
  · dsimp only
    split
    · unfold ReplGame.wbG; split <;> rfl
    · rfl
  · rfl

theorem gainFromDamage_tk (src : Nat) (g : Game) (pl n : Nat) : (gainFromDamage src g pl n).tk = g.tk := by
  simp only [gainFromDamage]; split
  · unfold ReplGame.wbG; split <;> rfl
  · exact prim_tk _ _ _

theorem damagePlayer_tk (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    (damagePlayer src g pl n cmb).tk = g.tk := by
  simp only [damagePlayer]; split
  · simp only [damageWithoutLifeLoss, cdmRec_eq, ReplGame.wbG]; split <;> rfl
  · exact prim_tk _ _ _

theorem infectDamagePlayer_tk (src : Nat) (g : Game) (pl n : Nat) (cmb : Bool) :
    (infectDamagePlayer src g pl n cmb).tk = g.tk := by
  unfold infectDamagePlayer; split
  · simp only [infectDamageWithoutPoison, ReplGame.wbG]; split <;> rfl
  · rfl

theorem damageObject_tk (sp : SB.Perm) (src t n : Nat) (g : Game) :
    (damageObject sp src t n g).tk = g.tk := by
  unfold damageObject damageObjectBook
  split
  · rfl
  · split <;> rfl

theorem primD_tk (sp src) (g : Game) (q : Prim) : (primD sp src g q).tk = g.tk := by
  cases q <;> simp only [primD] <;> (repeat' split) <;> (try simp only [prim_tk, toxG_tk, gainFromDamage_tk, damagePlayer_tk, infectDamagePlayer_tk, damageObject_tk]) <;> rfl

/-- R106 (GAPS 373): no effect changes the variant structure -/
theorem run_tk : ∀ (e : EffI) (g : Game), Game.tk (e.run g) = Game.tk g
  | .prims src ps, g => runPrims_tk src ps g
  | .primsK src ps, g => foldl_tk _ (fun h q => primD_tk _ _ h q) ps g
  | .leave t z, g => by simp only [EffI.run]; split; rfl; exact moveBf_tk _ _ _
  | .token p, g => rfl
  | .tokenOf pk, g => by simp only [EffI.run]; split <;> rfl
  | .prepareCopy source profile, g => by
      rcases PrepareOne.ensureCopy_cases profile g source with same | ⟨_, _, _, same⟩ <;>
        simp only [EffI.run, same, Game.tk]
  | .offerCopy player source, g => by
      rcases offerFreeCopyRun_cases g player source with same | ⟨_, _, same⟩ <;>
        simp only [EffI.run, same, Game.tk]
  | .emblem _, g => rfl
  | .first q z, g => by simp only [EffI.run, StickerClock.renewSelected]; split; rfl; exact (entZ_tk _ _ _).trans (moveFirst_tk _ _ _)
  | .move t z, g => by simp only [EffI.run]; split; rfl; exact (entZ_tk _ _ _).trans (moveFirst_tk _ _ _)
  | .tap t on, g => setTap_tk g t on
  | .control t pl, g => by simp only [EffI.run]; split <;> rfl
  | .animate t, g => rfl
  | .typeC _ _ _ _ _ _ _ _, g => rfl
  | .fromOut pl q z, g => bringOut_tk g pl q z
  | .joinAtk _ _ _, g => rfl
  | .desig t d on, g => rfl
  | .destroy t rz, g => by
      rcases destroy_shape g t rz with e | e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_tk _ _ _
  | .sacrifice t rz, g => by
      rcases sacrifice_shape g t rz with e | ⟨z, _, _, e⟩ <;> rw [e] <;> first | rfl | exact moveBf_tk _ _ _
  | .book f hf, g => by
      show ((f g).team, (f g).tshare, (f g).emp) = _; rw [hf.team g, hf.tshare g, hf.emp g]; rfl
  | .gen f b _ hb, g => by
      show ((b g).team, (b g).tshare, (b g).emp) = _; rw [hb.team g, hb.tshare g, hb.emp g]; rfl
  | .lose _, _ => rfl
  | .delay _ _ _ _ _, g => rfl
  | .attach a t, g => attachG_tk g a t
  | .attachP a q, g => attachPG_tk g a q
  | .putOnto t h, g => putOnto_tk g t h
  | .putOntoC t, g => putOnto_tk g t _
  | .under e pl, g => by simp only [EffI.run]; split; rfl; exact run_tk e g
  | .bind e k, g => by
      show Game.tk ((k g.fresh).run (e.run g)) = _
      rw [run_tk (k g.fresh) _, run_tk e g]
  | .seq a b, g => by
      show Game.tk (b.run (a.run g)) = _
      rw [run_tk b _, run_tk a g]
  | .bottom _ _, g => rfl
  | .arrange _ _ _ _ _, g => rfl
  | .draw _, g => by simp only [EffI.run]; split; rfl; split; exact moveFirst_tk _ _ _; rfl
  | .choose pl k imp d n f o, g => run_tk (o (pickC g pl k imp d n f)) g
  | .look r k, g => run_tk (k (r g)) g
  | .lookToken r k, g => run_tk (k (r g)) g


def TR (s s' : WG) : Prop := s'.g.tk = s.g.tk

theorem TR.same {s s' : WG} (h : s'.g.tk = s.g.tk) : TR s s' := h

theorem TR.after {a b c : WG} (h2 : TR b c) (h1 : TR a b) : TR a c := Eq.trans h2 h1

theorem TR.mid {a a' b b' : WG} (h : TR a' b') (e3 : b.g.tk = b'.g.tk)
    (e1 : a'.g.tk = a.g.tk) : TR a b := by
  unfold TR at *; rw [e3, h, e1]

theorem step_tk (g : Game) : (Gm.step g).tk = g.tk := by unfold Gm.step; split <;> rfl

theorem drawC_tk (X : RCtx) (ap : Nat) (g : Game) : (drawC X ap g).tk = g.tk := by
  unfold drawC; split
  · exact run_tk _ g
  · unfold drawG; split <;> rfl

theorem primR_tk (pick rs src) (g : Game) (q : Prim) : (primR pick rs src g q).tk = g.tk := by
  unfold primR; split
  · rfl
  · exact prim_tk _ _ _

theorem primRD_tk (sp pick rs src) (g : Game) (q : Prim) : (primRD sp pick rs src g q).tk = g.tk := by
  have hw : (wbG (replTrace pick rs q) g).tk = g.tk := by unfold wbG; split <;> rfl
  unfold primRD; split
  · rfl
  · split
    · exact hw
    · rw [primD_tk]; exact hw

theorem primGR_tk (sp pick rs src) (g : Game) (q : Prim) : (ReplDmg.primGR sp pick rs src g q).tk = g.tk := by
  have hw : ∀ s q off tr, (ReplDmg.wbB s q off tr g).tk = g.tk := by
    intro s q off tr; obtain ⟨e, ev, he⟩ := ReplDmg.wbB_eq s q off tr g; rw [he]; rfl
  unfold ReplDmg.primGR; split
  · exact primRD_tk _ _ _ _ _ _
  · split
    · rfl
    · split
      · exact hw _ _ _ _
      · rw [primD_tk]; exact hw _ _ _ _

theorem damageStepR_tk (X : RCtx) (g : Game) (ds asg) : (damageStepR X g ds asg).tk = g.tk :=
  (foldl_tk _ (fun h source => gainFromDamage_tk source h _ _) _ _).trans
    (foldl_tk _ (fun h a => primGR_tk _ _ _ _ h _) _ g)

private theorem discardWithReplacement_tk (g : Game) (pl i : Nat) :
    (discardWithReplacement g pl i).tk = g.tk := by
  have frame : (discardWithReplacement g pl i).tk = (discardMove g pl i).tk :=
    (discardWithReplacement_fields g pl i).2.2.2
  refine frame.trans ?_
  rcases discardMove_cases g pl i with same | moved | ⟨card, _, _, mods, entered⟩
  · rw [same]; rfl
  · rw [moved]; exact run_tk _ _
  · rw [entered]
    exact (castFallbackEnter_fields _ card mods).2.2.1

private theorem discardTo_tk (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) :
    (discardTo R pl ids g).tk = g.tk := by
  unfold discardTo
  exact foldl_tk _ (fun h i => by split; exact discardWithReplacement_tk h pl i; rfl) ids g

theorem discG_tk (R : Rules) (pl : Nat) (ids : List Nat) (g : Game) : (discG R pl ids g).tk = g.tk := by
  unfold discG; dsimp only; split
  · exact discardTo_tk R pl ids g
  · exact discardTo_tk R pl ids g

theorem discTeamG_tk (R : Rules) (ap : Nat) (ids : List Nat) (g : Game) :
    (discTeamG R ap ids g).1.tk = g.tk := by
  apply discTeamG_preserves R ap ids g (fun state => state.tk = g.tk) rfl
  · exact fun state pl h => (discardTo_tk R pl ids state).trans h
  · exact fun _ h => h

theorem dropC_tk (c : CS) : (dropC c).ps.s.g.tk = c.ps.s.g.tk := by
  show (c.ps.s.g.fcast.foldl dropOne c.ps.s.g).tk = _
  exact foldl_tk _ (fun g f => (dropOne_fields g f).2.2.1) _ _

syntax "gtk" : tactic
macro_rules | `(tactic| gtk) => `(tactic| first | rfl | (split <;> gtk) |
  (simp (config := { failIfUnchanged := true }) only [Gm.step, wstep, lay, setPT, setTY, GameValidStack.leaveStack, GameValidStack.leaveRaw, GameValidStack.lsS, finishLeave_tk, ReplStack.fin, ReplStack.hookG, ReplStack.outG,
    moveStackObj, counterWG, attachT, attachG_tk, attachPG_tk, runPrims_tk, moveFirst_tk, moveBf_tk, setTap_tk,
    putOnto_tk, step_tk, tapAll_tk, sacAll_tk, retAll_tk, exGy_tk, exileCastCosts_tk, TMove.apply, editG, setGame, damageStep, enter, untapStepG, cleanupG, drawG, damageStepR_tk, discG_tk, discTeamG_tk] <;> gtk))

macro "tr_rfl" : tactic => `(tactic| (apply TR.same; gtk))
macro "tr_by " t:term : tactic => `(tactic| (apply TR.mid ($t) <;> gtk))

/-! ## the window, resolution, priority -/

theorem wstepL_tr (abil) (s : WG) : TR s (wstepL abil s) := by
  unfold wstepL wstep; split
  · exact TR.same (step_tk _)
  · tr_rfl

theorem window_tr (abil) (k a : Nat) (s : WG) : TR s (window (wsys abil) k a s) := by
  unfold window
  exact sbaFix_pres (wsys abil).toSBASys (fun t => TR s t)
    (fun t ht => (wstepL_tr abil t).after ht) s (by tr_rfl)

/-- trigC: fired once-only triggers and expired ones go, new ones get fresh uids -/
theorem trigC_tr (abil fx once pre) (cc : CC) : TR cc.c.ps.s (trigC abil fx once pre cc).c.ps.s := by tr_rfl

theorem begT_tr (abil p) (s : WG) {fx once mo} : TR s (begT abil p s fx once mo) := by tr_rfl

theorem auraRes_tr (ts ok x) (s : WG) : TR s (auraRes ts ok x s) := by
  rcases auraRes_cases ts ok x s with e | ⟨a, t, e⟩ <;> rw [e] <;> tr_rfl

theorem resolveTop_tr (abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, TR s (eff x s))
    (k a : Nat) (s : WG) : TR s (resolveTopPrepared abil eff k a s) := by
  unfold resolveTopPrepared; split
  · tr_rfl
  · exact (window_tr _ _ _ _).after ((hE _ _).after (TR.same rfl))

theorem gpass_tr (t abil) (eff : (Nat × Nat) → WG → WG) (hE : ∀ x s, TR s (eff x s)) (p : PS) :
    TR p.s (gpassPrepared t abil eff p).s := by
  unfold gpassPrepared; split
  · tr_rfl
  · split
    · tr_rfl
    · tr_by resolveTop_tr abil eff hE _ _ _

theorem leaveStack_tr (s : WG) (t : Nat) (z : Zone) : TR s (leaveStack s t z) := by tr_rfl


theorem effOf_tr (tbl : (Nat × Nat) → EffI) (x) (s : WG) : TR s (effOf tbl x s) := run_tk (tbl x) s.g

theorem counterWG_tr (s : WG) (t : Nat) : TR s (counterWG s t) := by
  unfold counterWG
  dsimp only
  split
  · tr_rfl
  · split <;> exact leaveStack_tr _ _ _

theorem effC_tr (tbl : (Nat × Nat) → EffI × Option Nat) (x) (s : WG) : TR s (effC tbl x s) := by
  unfold effC; split
  · exact effOf_tr _ x s
  · refine TR.after (b := effOf (fun y => (tbl y).1) x s) ?_ (effOf_tr _ x s)
    exact counterWG_tr _ _

theorem copyWG_tr (s : WG) (t : Nat) (c : Option Nat) (lastKnown : Bool := false) : TR s (copyWG s t c lastKnown) := by
  unfold TR copyWG; split <;> first | rfl | (split <;> rfl)

theorem effCC_tr (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x) (s : WG) :
    TR s (effCC tbl x s) := by
  unfold effCC; split
  · exact resolveTriggeredCopies_preserves _ _ (TR s)
      (fun t c lastKnown _ h => (copyWG_tr t _ (some c) lastKnown).after h) (effC_tr _ x s)
  · exact (copyWG_tr _ _ _).after (effC_tr _ x s)

theorem sxoRun_tr (s : WG) : TR s (sxoRun s) :=
  sxoRun_ind (TR) (fun _ => by tr_rfl) (fun _ _ _ a b => b.after a) (fun _ => by tr_rfl) (fun t q => by
    unfold sxoOne; split
    · split
      · exact leaveStack_tr _ _ _
      · exact (show TR (leaveStack t q.1 .exile) _ by tr_rfl).after (leaveStack_tr _ _ _)
    · exact leaveStack_tr _ _ _) s

theorem effF_tr (tbl dest) (x) (s : WG) : TR s (effF tbl dest x s) := by
  unfold effF; split
  · obtain ⟨_, _, _, frame⟩ :=
      resolveSpellExit_frame s.g (sxoRun (effCC tbl x s)) x.1 (dest x.1)
    rw [frame]
    simpa only [resolveSpellMove, TR, Game.tk] using
      (leaveStack_tr (sxoRun (effCC tbl x s)) x.1 (spellResolutionZone s.g x.1 (dest x.1))).after ((sxoRun_tr _).after (effCC_tr tbl x s))
  · exact (sxoRun_tr _).after (effCC_tr tbl x s)

theorem effT0_tr (tbl dest tgt legal) (x) (s : WG) : TR s (effT0 tbl dest tgt legal x s) := by
  unfold effT0; split
  · split
    · tr_rfl
    · split
      · exact counterWG_tr s (wardTgt x).1
      · obtain ⟨st, e, ev, he⟩ := eraseU_eq s (wardTgt x).1; rw [he]; tr_rfl
  split
  · exact (auraRes_tr _ _ _ _).after ((effF_tr _ dest x _).after (show TR s (if isSpell x then s else curSet x (tgt x) legal s) by split <;> tr_rfl))
  · split <;> tr_rfl

theorem effT_tr (tbl dest tgt legal) (x) (s : WG) : TR s (effT tbl dest tgt legal x s) :=
  effT0_tr tbl dest (tgtE s tgt) legal x s

/-! ## player moves -/

theorem xPay_tk (a : Ab) (pl src : Nat) (cs : List Nat) (g : Game) : (xPay a pl src cs g).tk = g.tk := by
  obtain ⟨f, e, _⟩ := xPay_shape a pl src cs g; rw [e]; rfl
theorem crewRec_tk (g : Game) (src : Nat) (a : Ab) (cs : List Nat) : (crewRec g src a cs).tk = g.tk := rfl
theorem exhMark_tk (g : Game) (pl src k : Nat) (b : Bool) : (exhMark g pl src k b).tk = g.tk := by cases b <;> rfl
theorem loyG_tk (g : Game) (src : Nat) (l : Option Int) : (loyG g src l).tk = g.tk := by
  cases l with
  | none => rfl
  | some n => simp only [loyG]; split <;> rfl
theorem moveActivationSource_tk (g : Game) (q : GO → Bool) (z : Zone) :
    (moveActivationSource g q z).tk = g.tk := by
  rcases moveActivationSource_cases g q z with same | moved | ⟨o, _, _, entered⟩
  · rw [same]
  · rw [moved]; exact moveFirst_tk _ _ _
  · rw [entered]; rfl

theorem discSelf_tk (g : Game) (pl src : Nat) : (discSelf g pl src).tk = g.tk := by
  unfold discSelf
  split <;> first | rfl | exact moveActivationSource_tk _ _ _

theorem selfCost_tk (a : Ab) (g : Game) (pl src : Nat) : (selfCost a g pl src).tk = g.tk :=
  selfCost_ind (fun next => next.tk = g.tk) _ _ _ _ rfl
    (fun z => moveActivationSource_tk _ _ z) rfl


theorem cast_tr (cost sorc mp) (c : CS) (pl i : Nat) : TR c.ps.s (Gm.cast cost sorc mp c pl i).ps.s := by
  unfold TR Gm.cast
  split; · rfl
  split; · rfl
  split; · rfl
  split <;> rfl

theorem activate_tr (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) : TR c.ps.s (activate abil m c pl src k cs).ps.s := by
  unfold TR activate actBf
  by_cases h1 : seatAllowed c.ps.s.g c.ps.holder pl = false
  · rw [if_pos h1]
  rw [if_neg h1]
  cases findBf c.ps.s.g src with
  | none =>
    rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    exact selfCost_tk _ _ _ _
  | some o =>
    dsimp only
    by_cases h2 : o.p.ctrl ≠ pl
    · rw [if_pos h2]
    rw [if_neg h2]
    cases (abil o)[k]? with
    | none => rfl
    | some a =>
      dsimp only
      split; · rfl
      split; · rfl
      cases payS c pl (battlefieldActivationCost c.ps.s pl src k a) with
      | none => rfl
      | some p' =>
        dsimp only
        cases hq : payCtrs c.ps.s.g pl a.ctrC with
        | none => rfl
        | some g0 =>
          obtain ⟨f, rfl⟩ := payCtrs_only pl _ _ _ hq
          simp only [xPay_tk, crewRec_tk, exhMark_tk, sacAll_tk, sacSelf_tk, loyG_tk, tapAll_tk]
          split
          · exact setTap_tk _ _ _
          · split
            · exact setTap_tk _ _ _
            · rfl

theorem activateMana_tr (mab paying) (c : CS) (pl src k : Nat) :
    TR c.ps.s (activateMana mab paying c pl src k).ps.s := by
  unfold TR activateMana
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  show (if _ then _ else _ : Game).tk = _
  split
  · exact setTap_tk _ _ _
  · rfl

theorem move_tr (R : Rules) (m : Move) (c : CS) : TR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | cast pl i => (rw [Move.apply_cast]; split; tr_rfl; (unfold xsCast; split; tr_by cast_tr _ _ _ c pl i; tr_by cast_tr _ _ _ c pl i))
  | act pl src k cs => tr_by activate_tr _ _ c pl src k cs
  | mana pl src k paying => tr_by activateMana_tr _ _ c pl src k
  | pass => tr_by gpass_tr _ _ _ (fun x s => effOf_tr R.eff x s) c.ps

theorem tmove_tr (R : Rules) (m : TMove) (c : CS) : TR c.ps.s (m.apply R c).ps.s := by
  cases m with
  | base m => tr_by move_tr R m c
  | check k active => tr_by window_tr R.abil k active _
  | _ => tr_rfl

theorem wardPay_tk (R : Rules) (c : CS) : (wardPay R c).ps.s.g.tk = c.ps.s.g.tk := by
  rcases wardPay_cases R c with e | ⟨x, rest, P, S, pl, g', _, _, hc, e⟩ <;> rw [e]
  · show g'.tk = c.ps.s.g.tk
    exact hc.pres (fun g => g.tk = c.ps.s.g.tk) (fun e g he hg => by
      rw [run_tk e g]; exact hg) rfl

theorem tmoveT_tr (R : Rules) (ctr cpy dest tgt legal) (m : TMove) (c : CS) :
    TR c.ps.s (m.applyT R ctr cpy dest tgt legal c).ps.s := by
  unfold TMove.applyT; split
  · have hw : TR c.ps.s (wardPay R c).ps.s := TR.same (wardPay_tk R c)
    exact (gpass_tr _ _ _ (fun x s => effT_tr _ dest tgt legal x s) (wardPay R c).ps).after hw
  · tr_by tmove_tr R _ c

theorem tplayT_tr (R : Rules) (ctr cpy dest tgt legal) :
    ∀ (ms : List TMove) (c : CS), TR c.ps.s (tplayT R ctr cpy dest tgt legal ms c).ps.s
  | [], _ => by tr_rfl
  | m :: ms, c => (tplayT_tr R ctr cpy dest tgt legal ms _).after (tmoveT_tr R ctr cpy dest tgt legal m c)

/-! ## the combat loop (CMove) -/

theorem cmove_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) (m : CMove) (s : CC) :
    TR s.c.ps.s (m.apply R ctr cpy dest tgt legal X s).c.ps.s := by
  show TR s.c.ps.s (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s
  cases m with
  | t m =>
    have := tmoveT_tr R ctr cpy dest tgt legal m s.c
    cases m <;> tr_by this
  | block dp B => tr_rfl
  | protect _ _ _ => simp only [CMove.apply0]; split <;> tr_rfl
  | band _ _ => tr_rfl
  | attackAt ap as =>
    simp only [CMove.apply0]
    tr_by tmoveT_tr R ctr cpy dest tgt legal (.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))) s.c
  | draw ap =>
    show TR s.c.ps.s (window (wsys R.abil) R.table.n ap { s.c.ps.s with g := drawC X ap s.c.ps.s.g })
    exact (window_tr _ _ _ _).after (drawC_tk X ap s.c.ps.s.g)
  | fight dp asg => simp only [CMove.apply0]; split <;> tr_rfl

/-- the combat loop keeps TR (no delayed trigger returns) -/
theorem cplay_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal) :
    ∀ (ms : List CMove) (s : CC), TR s.c.ps.s (cplay R ctr cpy dest tgt legal X ms s).c.ps.s
  | [], _ => by tr_rfl
  | m :: ms, s => (cplay_tr R X ctr cpy dest tgt legal ms _).after (cmove_tr R X ctr cpy dest tgt legal m s)

/-! ## the rules' own turn flow (FC) -/

theorem entW_tr (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) : TR s (entW R X p s) := by
  let entered := entW0 R X p s
  let more := phEvs p s.g ++ entryFaceTurnEvents p s.g entered.g ++
    loreEvs p s.g ++ stepTbaEvents R X p s.g
  change TR s (begT R.abil p entered R.tmore R.tonce more)
  refine (begT_tr _ _ _).after ?_
  show TR s (entW0 R X p s)
  unfold entW0; split
  · apply (window_tr _ _ _ _).after
    exact drawStepC_preserves X p.active s.g (fun state => state.tk = s.g.tk) rfl
      (fun state seat h => (drawC_tk X seat state).trans h)
  · split
    · tr_rfl
    · apply TR.same
      show (tbaG R p (loreG p (enterPDN X p s.g))).tk = s.g.tk
      rw [show (tbaG R p (loreG p (enterPDN X p s.g))).tk = (loreG p (enterPDN X p s.g)).tk by unfold tbaG; split <;> rfl]
      rw [show (loreG p (enterPDN X p s.g)).tk = (enterPDN X p s.g).tk by unfold loreG; split <;> rfl]
      unfold enterPDN; split
      · unfold dnEnter
        split <;> change (phasePrepare s.g.out (phStep p.active s.g)).tk = s.g.tk <;>
          rw [phasePrepare_frame (·.tk) (fun _ _ _ => rfl)] <;> rfl
      · show (enter p s.g).tk = s.g.tk; unfold enter; split <;> first | rfl | (simp only [drawG]; split <;> rfl)


theorem thenW_tr (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : TR s (thenW R X p src s) := by
  unfold thenW; split
  · tr_rfl
  · rename_i e _
    exact (window_tr _ _ _ _).after (TR.same (run_tk e s.g))

theorem advStepX_tr (R : Rules) (X : RCtx) (a : Bool) (fs : FS) : TR fs.ps.s (advStepX R X a fs).ps.s := by
  unfold advStepX; dsimp only; split
  · tr_rfl
  · tr_by (entW_tr R X _ _).after (thenW_tr R X _ _ _)

theorem settleC_tr (R : Rules) (c : CS) : TR c.ps.s (settleC R c).ps.s := by
  unfold settleC; split
  · tr_rfl
  · tr_by window_tr R.abil _ _ _

theorem landC_tr (R : Rules) (c : CS) (pl i : Nat) : TR c.ps.s (landC R c pl i).ps.s := by
  unfold landC; split
  · rfl
  · rename_i o ho
    by_cases h1 : R.isLand o.p.name = true
    · by_cases h2 : landDest c.ps.s.g o.p.id o.zone = .battlefield
      · simp only [h1, h2, ne_eq, not_true_eq_false, ite_true, ite_false]; rfl
      · simp only [h1, h2, ne_eq, not_false_eq_true, ite_true]
        show Game.tk ((EffI.first _ _).run c.ps.s.g) = _
        rw [first_run_other _ _ _ h2 (landDest_ns _ _ _).1 (landDest_ns _ _ _).2]; exact moveFirst_tk _ _ _
    · simp only [h1, Bool.false_eq_true, ite_false]; rfl

theorem fcstep_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    TR s.cc.c.ps.s (fcstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s :=
  Lib.fcstep_rel (TR) (fun _ => TR.same rfl) TR.after R X ctr cpy dest tgt legal a s i (hDelayed := fun _ _ => TR.same rfl) (hpay := fun w _ e _ => TR.same (run_tk e w.g)) (h93 := fun _ _ _ => TR.same rfl)
    (cmove_tr · X ctr cpy dest · legal) (trigC_tr) (fun _ _ => by tr_rfl) (fun _ _ _ => by tr_rfl) (settleC_tr R)
    (fun X' fs => advStepX_tr R X' a fs) (landC_tr R) (fun mv _ _ => by unfold preAct; split <;> tr_rfl)
    (fun ids => TR.same (discTeamG_tk R s.pos.active ids s.cc.c.ps.s.g))
    (fun _ => by tr_rfl) (fun _ _ _ _ => by tr_rfl) (fun _ => by tr_rfl)
    (fun R' fd alt nm sp ad gx pl n => TR.same (by obtain ⟨d, k, q, t, u, x, e⟩ := castMark_shape R' fd alt nm s.cc.c.ps.s.g sp ad gx; show (phyG pl n (xcMark R' nm (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx))).tk = _; rw [show ∀ g, (phyG pl n g).tk = g.tk from fun g => by unfold phyG; split <;> rfl]; show (castMark R' fd alt nm s.cc.c.ps.s.g sp ad gx).tk = _; rw [e]; rfl)) (fun _ _ _ _ _ _ => TR.same (by show (moveFirst _ _ _).tk = _; exact moveFirst_tk _ _ _)) (fun k pl => TR.same (by
      change (specialActionPayLife pl ((R.sa k).lifeFee s.pos s.cc.c.ps.s.g pl)
        (specialActionPaid (R.sa k) s.pos s.cc.c pl)).ps.s.g.tk = _
      unfold specialActionPayLife
      dsimp only [setGame]
      split
      · rfl
      · rw [prim_tk]
        unfold ReplGame.wbG
        split <;> rfl))
    (fun w player id => TR.same (bringOut_tk w.g player (fun card => card.p.id == id) .hand))
    (fun w player id => TR.same (discardWithReplacement_tk w.g player id))

/-- whole games in the rules' turn order keep TR -/
theorem fcrun_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), TR s.cc.c.ps.s (fcrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by tr_rfl
  | i :: is, s => (fcrun_tr R X ctr cpy dest tgt legal a is _).after (fcstep_tr R X ctr cpy dest tgt legal a s i)

theorem gstep_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    TR s.cc.c.ps.s (gstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold gstep; split
  · tr_rfl
  · split
    · tr_by fcstep_tr R X ctr cpy dest tgt legal a s _
    · tr_by GameValidAll.fcstepF_relW (TR) (fun _ => TR.same rfl) TR.after R ctr cpy dest tgt legal X a (fun s i => fcstep_tr R X ctr cpy dest tgt legal a s i) (fun _ _ _ => by tr_rfl) s i   -- R96

theorem grun_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) :
    ∀ (is : List FIn) (s : FC), TR s.cc.c.ps.s (grun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by tr_rfl
  | i :: is, s => (grun_tr R X ctr cpy dest tgt legal a is _).after (gstep_tr R X ctr cpy dest tgt legal a s i)

/-! ## 800.4a players leaving -/

theorem purge_tr (pl : Nat) (s : WG) : TR s (purge pl s) := by tr_rfl

theorem purgeFold_tr : ∀ (l : List Nat) (s : WG),
    TR s (l.foldl (fun s p => if lostAt s.g p then purge p s else s) s)
  | [], _ => by tr_rfl
  | p :: ps, s => by
    simp only [List.foldl_cons]
    refine (purgeFold_tr ps _).after ?_
    split <;> tr_rfl

theorem purgeAll_tr (s : WG) : TR s (purgeAll s) := purgeFold_tr _ s

theorem purgeFC_tr (R : Rules) (s : FC) : TR s.cc.c.ps.s (purgeFC R s).cc.c.ps.s :=
  (settleC_tr R (pcs s)).after (purgeAll_tr s.cc.c.ps.s)

theorem annFC_tr (R ctr cpy dest tgt legal X) (s : FC) :
    TR s.cc.c.ps.s (annFC R ctr cpy dest tgt legal X s).cc.c.ps.s := by
  unfold annFC; split
  · tr_rfl
  · exact annLoop_ind (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
      (fun cc => TR s.cc.c.ps.s cc.c.ps.s)
      (fun cc h => (cmove_tr _ X ctr cpy dest _ legal _ _).after ((trigC_tr _ _ _ _ _).after (TR.after (TR.same rfl) h)))
      annFuel s.cc (by tr_rfl)

/-- R35: the "any time" day/night step (FC.dn and Game.tback only) keeps the relation -/
theorem dnFC_tr (X : RCtx) (t : FC) {a : WG} (h : TR a t.cc.c.ps.s) : TR a (dnFC X t).cc.c.ps.s :=
  (show TR t.cc.c.ps.s (dnFC X t).cc.c.ps.s by tr_rfl).after h

theorem lstep_tr (R : Rules) (X : RCtx) (ctr cpy dest tgt legal a) (s : FC) (i : FIn) :
    TR s.cc.c.ps.s (lstep R ctr cpy dest tgt legal X a s i).cc.c.ps.s := by
  unfold lstep; split
  · tr_rfl
  · split
    · apply (annFC_tr R ctr cpy dest tgt legal X _).after ((purgeFC_tr R _).after (dnFC_tr X _ _))
      exact TR.mid (cmove_tr R X ctr cpy dest tgt legal _ _) rfl (dropC_tk _)
    · exact (annFC_tr R ctr cpy dest tgt legal X _).after ((purgeFC_tr R _).after (dnFC_tr X _ (gstep_tr R X ctr cpy dest tgt legal a s i)))

/-- MAIN THEOREM: over whole games with players leaving, for any inputs and any cards, the
delayed triggers at the end were there at the start or are new (uid ≥ the start counter) -/
theorem lrun_tr (R : Rules) (ctr cpy dest tgt legal) (X : RCtx) (a) :
    ∀ (is : List FIn) (s : FC), TR s.cc.c.ps.s (lrun R ctr cpy dest tgt legal X a is s).cc.c.ps.s
  | [], _ => by tr_rfl
  | i :: is, s => (lrun_tr R ctr cpy dest tgt legal X a is _).after (lstep_tr R X ctr cpy dest tgt legal a s i)


end CR.TeamRun
