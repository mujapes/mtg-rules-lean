import CR.KwColour
import CR.GameValidAll
import CR.PostMoveLoop
/-!
# 115.10 "becomes the target" events in the loop (601.2c, 602.2b, 702.21a)

When a cast (601.2c) or an activation (602.2b) puts stack entry x on the stack, the loop step
`fcAct` appends one becomes-target event per chosen target of x (`tgtEvs`: `.target` for an
object, `.targetPl` for a player), controlled by the player who cast/activated it. The events
join the move's other events, so `trigC` collects what they trigger (ward among them) and the
window puts it on the stack before anyone gets priority.

Theorems (all states, all cards):
* `tgtEvs_put`: a cast/activation that pushed x emits exactly `(tgt x).map (tgtEv x.1 holder)`
* `tgtEvs_count`: each target t of x gives exactly as many events as times t was chosen (once
  per choice) — `tgtEv` is injective
* `tgtEvs_other`: nothing else (passes, combat, turn steps) emits target events
* `ward_in_loop`: a spell or ability an opponent puts on the stack targeting a permanent with
  ward k: the ward trigger for it is on the stack after the move's trigger window
* `ward_on_cast`: the same for every cast, with the event bookkeeping discharged
* 603.3d triggered abilities: the window logs every waiting ability it puts (`window_logs`);
  `annW` announces exactly the ones logged since the last announcement (`annEvs_count`: one event
  per target per trigger, `annW_done`: never twice); `ward_on_trigger`: a triggered ability put
  on the stack by the move's window, targeting an opponent's permanent with ward, puts the ward
  trigger on the stack in the same input's second round
* 701.6a for abilities: see KwColour `ward_unpaid_counters_ability`
-/
namespace CR.TargetEvents
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.SB

theorem tgtEv_inj (x : Nat × Nat) (ix ctl : Nat) : Function.Injective (tgtEv x ix ctl) := by
  intro a b h
  cases a <;> cases b <;> simp [tgtEv] at h <;> simp [h]

theorem count_map_tgtEv (x : Nat × Nat) (ix ctl : Nat) (t : Tgt) : ∀ l : List Tgt,
    (l.map (tgtEv x ix ctl)).count (tgtEv x ix ctl t) = l.count t
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.count_cons, count_map_tgtEv x ix ctl t l]
    have : (tgtEv x ix ctl a == tgtEv x ix ctl t) = (a == t) := by
      by_cases e : a = t
      · simp [e]
      · have : tgtEv x ix ctl a ≠ tgtEv x ix ctl t := fun h => e (tgtEv_inj _ _ _ h)
        rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr e]
    rw [this]

/-- the entry code and targets a put entry x announces: a spell (ix 0, its cast choice), an ability
entry (ix = its own entry id + 1, its own record's targets) -/
def putTs (tgt : (Nat × Nat) → List Tgt) (post : CC) (x : Nat × Nat) : Nat × List Tgt :=
  if isSpell x then (0, tgt x) else match recOf post.c.ps.s x with
    | some r => (r.1 + 1, r.2)
    | none => (0, [])

/-- THEOREM (115.10, 601.2c/602.2b): a cast or activation that pushed x onto the stack emits one
event per chosen target of x (its own targets), in the chosen order, controlled by the caster -/
theorem tgtEvs_put (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) :
    tgtEvs tgt m pre post = (putTs tgt post x).2.map (tgtEv x (putTs tgt post x).1 pre.c.ps.holder) := by
  simp only [tgtEvs, hm, hs, if_true, putTs]
  split
  · rfl
  · split <;> simp_all

/-- THEOREM (115.10): every target chosen gets exactly one event per time it was chosen -/
theorem tgtEvs_count (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (t : Tgt) :
    (tgtEvs tgt m pre post).count (tgtEv x (putTs tgt post x).1 pre.c.ps.holder t) = (putTs tgt post x).2.count t := by
  rw [tgtEvs_put tgt m pre post x hm hs]; exact count_map_tgtEv _ _ _ _ _

/-- 115.10a: being affected by the instruction does not emit a
becomes-a-target event if the object or player was never chosen. -/
theorem unchosen_target_event_count (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat)
    (hm : putsTgt m = true) (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack)
    (target : Tgt) (h : target ∉ (putTs tgt post x).2) :
    (tgtEvs tgt m pre post).count (tgtEv x (putTs tgt post x).1 pre.c.ps.holder target) = 0 := by
  rw [tgtEvs_count tgt m pre post x hm hs]
  exact List.count_eq_zero_of_not_mem h

/-- a chosen object target gives its `.target` event -/
theorem tgtEvs_obj (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (i : Nat) (hi : Tgt.obj i ∈ (putTs tgt post x).2) :
    Event.target x.1 i pre.c.ps.holder (putTs tgt post x).1 ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hi, rfl⟩

/-- a chosen player target gives its `.targetPl` event -/
theorem tgtEvs_pl (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (p : Nat) (hp : Tgt.pl p ∈ (putTs tgt post x).2) :
    Event.targetPl x.1 p pre.c.ps.holder (putTs tgt post x).1 ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

/-- THEOREM: moves other than casting/activating emit no cast/activation target events -/
theorem tgtEvs_other (tgt) (m : CMove) (pre post : CC) (hm : putsTgt m = false) :
    tgtEvs tgt m pre post = [] := by simp [tgtEvs, hm]

/-! ## 603.3d triggered abilities announce their targets -/

/-- THEOREM (603.3d + 115.10): the announcement's events, per logged trigger (offset j): its own
chosen targets, tagged with its own entry id -/
theorem annEvs_count (tgt legal) (s : WG) (y : Nat × Nat) (ix ctl : Nat) (t : Tgt) :
    (annEvs tgt legal s).count (tgtEv y ix ctl t) =
      ((newW s).map fun wj => (if trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 then
        (wch tgt s (s.ann + wj.2) wj.1).map (tgtEv wj.1.ab (s.efresh + wj.2 + 1) wj.1.ctrl) else []).count (tgtEv y ix ctl t)).sum := by
  unfold annEvs; rw [List.count_flatMap]; rfl

/-- one logged trigger: exactly one event per time each of its chosen targets was chosen -/
theorem annEvs_one (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (hl : s.plog.drop s.ann = [w]) (t : Tgt)
    (hok : trigOK (wtg tgt s s.ann w) legal s.g w = true) :
    (annEvs tgt legal s).count (tgtEv w.ab (s.efresh + 1) w.ctrl t) = (wch tgt s s.ann w).count t := by
  rw [annEvs_count]; simp [newW, hl, count_map_tgtEv, hok]

/-- THEOREM: after announcing, nothing is left to announce (no trigger announces twice) -/
theorem annW_done (tgt legal) (cc : CC) : annEvs tgt legal (annW tgt legal cc).c.ps.s = [] := by
  simp [annEvs, newW, annW, withEvs, setGame]

/-- a trigger logged after the last announcement is announced: its object targets give events
naming its own entry id -/
theorem annEvs_obj (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (j : Nat) (hw : (w, j) ∈ newW s) (i : Nat)
    (hi : Tgt.obj i ∈ wch tgt s (s.ann + j) w) (hok : trigOK (wtg tgt s (s.ann + j) w) legal s.g w = true) :
    Event.target w.ab.1 i w.ctrl (s.efresh + j + 1) ∈ annEvs tgt legal s :=
  List.mem_flatMap.mpr ⟨(w, j), hw, by simp only; rw [if_pos hok]; exact List.mem_map.mpr ⟨_, hi, rfl⟩⟩

/-! ## the window puts every waiting ability on the stack -/

theorem foldl_push_mem {τ : Type} (x : τ) : ∀ (l : List (Waiting τ)) (st : List τ),
    (x ∈ st ∨ ∃ w ∈ l, w.ab = x) → x ∈ l.foldl (fun st w => w.ab :: st) st
  | [], st, h => by
    rcases h with h | ⟨w, hw, _⟩
    · exact h
    · cases hw
  | w :: l, st, h => by
    simp only [List.foldl_cons]
    apply foldl_push_mem x l
    rcases h with h | ⟨v, hv, e⟩
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl (e ▸ List.mem_cons_self ..)
      · exact .inr ⟨v, hv, e⟩

/-- the window's SBA rounds keep the 603.3c legality data (R34) -/
theorem sbaFix_wlegal (abil) (s : WG) : (sbaFix (wsys abil).toSBASys s).wlegal = s.wlegal := by
  refine sbaFix_pres _ (fun t => t.wlegal = s.wlegal) ?_ s rfl
  intro t ht
  show (wstepL abil t).wlegal = s.wlegal
  unfold wstepL; split
  · unfold wstep; split <;> exact ht
  · exact ht

/-- the window puts every waiting ability that is not a modal trigger without a legal mode (603.3c, R34) -/
theorem window_puts (abil) (n a : Nat) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.pend)
    (present : waitingControllerPresent
      (lay (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty
        (sbaFix (wsys abil).toSBASys s).pt (sbaFix (wsys abil).toSBASys s).g) w.ctrl = true)
    (hl : ∀ g, s.wlegal g w.ab = true) :
    w.ab ∈ (window (wsys abil) n a s).stack := by
  have h1 : w ∈ (sbaFix (wsys abil).toSBASys s).pend := by
    refine sbaFix_pres _ (fun s => w ∈ s.pend) ?_ s hw
    intro s hs
    show w ∈ (wstepL abil s).pend
    unfold wstepL; split
    · exact wstep_keeps abil _ w hs
    · exact hs
  show w.ab ∈ putWaiting ((wsys abil).orderKey (sbaFix (wsys abil).toSBASys s) n a) ((wsys abil).pend (sbaFix (wsys abil).toSBASys s)) _
  unfold putWaiting
  apply foldl_push_mem
  refine .inr ⟨w, (List.mergeSort_perm _ _).mem_iff.mpr ((chosen_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨h1, ?_⟩)), rfl⟩
  simp [waitingAccepted, present, sbaFix_wlegal, hl]

/-- what the check move does to the stack: the window on the game -/
theorem check_stack (R ctr cpy dest tgt legal X) (n ap : Nat) (cc : CC) :
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X cc).c.ps.s.stack =
      (siegePriorityWindow R.abil n ap cc.c.ps.s).stack := rfl

/-- the window keeps what was already on the stack -/
theorem window_keeps (abil) (n a : Nat) (s : WG) (y : Nat × Nat) (hy : y ∈ s.stack) :
    y ∈ (window (wsys abil) n a s).stack := by
  have h1 : y ∈ (sbaFix (wsys abil).toSBASys s).stack := by
    refine sbaFix_pres _ (fun s => y ∈ s.stack) ?_ s hy
    intro s hs
    show y ∈ (wstepL abil s).stack
    unfold wstepL; split
    · unfold wstep; split <;> exact hs
    · exact hs
  show y ∈ putWaiting ((wsys abil).orderKey (sbaFix (wsys abil).toSBASys s) n a) _ _
  exact foldl_push_keep _ _ y h1

/-- the window keeps the trigger log and the announcement count through its SBA rounds -/
theorem sbaFix_log (abil) (s : WG) :
    (sbaFix (wsys abil).toSBASys s).plog = s.plog ∧ (sbaFix (wsys abil).toSBASys s).ann = s.ann := by
  refine sbaFix_pres _ (fun t => t.plog = s.plog ∧ t.ann = s.ann) ?_ s ⟨rfl, rfl⟩
  intro t ht
  show (wstepL abil t).plog = s.plog ∧ (wstepL abil t).ann = s.ann
  unfold wstepL; split
  · unfold wstep; split <;> exact ht
  · exact ht

/-- THEOREM (603.3d): the window logs exactly the waiting abilities it puts on the stack -/
theorem window_logs (abil) (n a : Nat) (s : WG) :
    (window (wsys abil) n a s).plog = s.plog ++ (sbaFix (wsys abil).toSBASys s).pend.filter (waitingAccepted (sbaFix (wsys abil).toSBASys s) (lay (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty (sbaFix (wsys abil).toSBASys s).pt (sbaFix (wsys abil).toSBASys s).g)) ∧
    (window (wsys abil) n a s).ann = s.ann := by
  have := sbaFix_log abil s
  show (sbaFix (wsys abil).toSBASys s).plog ++ _ = _ ∧ _ = _
  exact ⟨by rw [this.1], this.2⟩

theorem fcAgain_keeps (R ctr cpy dest tgt legal X ap) (cc : CC) (y : Nat × Nat) (hy : y ∈ cc.c.ps.s.stack)
    (hb : y ∉ annBad tgt legal (tchPrune R.trinst cc).c.ps.s) :
    y ∈ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.stack :=
  window_keeps R.abil _ _ _ y (dropAll_keep _ y hb _ hy)

/-! ## ward in real loop runs -/

/-- THEOREM (115.10 + 702.21a + 603.3): if a move casts or activates (pushing x, controlled by the
priority holder) and one target of x is a permanent o with ward k whose controller is an opponent
of that player, then after the input (its trigger rounds and windows) the ward trigger naming x
with cost k is on the stack. `hev`: the move kept the events it found (moves only append). -/
theorem revealAll_ls : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext lsTag = g.ext lsTag
  | [], _ => rfl
  | i :: l, g => by
    rw [List.foldl_cons, revealAll_ls l]
    unfold RevealLoop.revealOne; split
    · rfl
    · simp [Ext.emit, Ext.put, RevealLoop.revTag, lsTag]

theorem revealAll_20 : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext 20 = g.ext 20
  | [], _ => rfl
  | i :: l, g => by
    rw [List.foldl_cons, revealAll_20 l]
    unfold RevealLoop.revealOne; split
    · rfl
    · simp [Ext.emit, Ext.put, RevealLoop.revTag]

private theorem revealAll_stickers : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext StickerTrace.tag = g.ext StickerTrace.tag ∧
    ∀ r, StickerTrace.holder (l.foldl RevealLoop.revealOne g).evs r = StickerTrace.holder g.evs r
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | i :: l, g => by
    rw [List.foldl_cons]
    obtain ⟨rows, holds⟩ := revealAll_stickers l (RevealLoop.revealOne g i)
    refine ⟨rows.trans ?_, fun r => (holds r).trans ?_⟩
    · unfold RevealLoop.revealOne
      split
      · rfl
      · simp [Ext.emit, Ext.put, RevealLoop.revTag, StickerTrace.tag]
    · unfold RevealLoop.revealOne
      split
      · rfl
      · exact StickerTrace.holder_append _ _ _ (fun e mem j => by
          simp only [List.mem_singleton] at mem
          subst e
          rfl)

private theorem revealAll_counterStamps : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext counterStampTag = g.ext counterStampTag
  | [], _ => rfl
  | i :: l, g => by
    rw [List.foldl_cons, revealAll_counterStamps l]
    unfold RevealLoop.revealOne
    split
    · rfl
    · simp [Ext.emit, Ext.put, RevealLoop.revTag, counterStampTag]

private theorem revealAll_levelGrants : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext UNow.levelGrantTag = g.ext UNow.levelGrantTag
  | [], _ => rfl
  | i :: l, g => by
    rw [List.foldl_cons, revealAll_levelGrants l]
    unfold RevealLoop.revealOne
    split
    · rfl
    · simp [Ext.emit, Ext.put, RevealLoop.revTag, UNow.levelGrantTag]

private theorem revealAll_keywordBans : ∀ (l : List Nat) (g : Game),
    (l.foldl RevealLoop.revealOne g).ext keywordBanTag = g.ext keywordBanTag
  | [], _ => rfl
  | i :: l, g => by
    rw [List.foldl_cons, revealAll_keywordBans l]
    unfold RevealLoop.revealOne
    split
    · rfl
    · simp [Ext.emit, Ext.put, RevealLoop.revTag, keywordBanTag]

private theorem keywordBanMask_post (g : Game) (n0 id : Nat) :
    keywordBanMask (EnterTF.postMove g n0) id = keywordBanMask g id := by
  have rows : (EnterTF.postMove g n0).ext keywordBanTag = g.ext keywordBanTag :=
    revealAll_keywordBans (RevealLoop.leftDown g) g
  have clock : (EnterTF.postMove g n0).cleanups = g.cleanups := rfl
  unfold keywordBanMask lsLive
  rw [rows, clock]

/-- The layer pass uses the layer store, impending, sticker and counter timestamp records.
The event log is needed for the current holders of stickers. -/
def uG (g : Game) : Game :=
  { g with tback := [], ext := fun t =>
      if t == lsTag then g.ext lsTag else if t == 20 then g.ext 20
      else if t == StickerTrace.tag then g.ext StickerTrace.tag
      else if t == counterStampTag then g.ext counterStampTag
      else if t == UNow.levelGrantTag then g.ext UNow.levelGrantTag else [] }

theorem uNow_view (tb : Nat → TyV) (g : Game) (o : GO) :
    UNow.uNow tb g o = UNow.uNow tb (uG g) o := rfl

private theorem uNow_events (tb : Nat → TyV) (g : Game) (o : GO) (events : List Event)
    (holders : ∀ r, StickerTrace.holder events r = StickerTrace.holder g.evs r) :
    UNow.uNow tb { g with evs := events } o = UNow.uNow tb g o := by
  have own (x : GO) : UNow.uOwnOf { g with evs := events } x = UNow.uOwnOf g x := by
    have kw : kwEffsOf { g with evs := events } x = kwEffsOf g x := by
      simp only [kwEffsOf, counterKeywordEffects, recordedCounterStamp, stickerKeywordEffects, holders]
    unfold UNow.uOwnOf
    rw [kw]
    rfl
  have line (record : List Int) :
      UNow.stickerAbilityLine { g with evs := events } record = UNow.stickerAbilityLine g record := by
    have held : StickerTrace.holder ({ g with evs := events } : Game).evs record =
        StickerTrace.holder g.evs record := holders record
    simp only [UNow.stickerAbilityLine, held]
  have lines : UNow.stickerAbilityLine { g with evs := events } = UNow.stickerAbilityLine g :=
    funext line
  have rows : UNow.uRows { g with evs := events } = UNow.uRows g := by
    simp only [UNow.uRows, UNow.abilityLines, lines]
    rfl
  unfold UNow.uNow UNow.uOwn
  simp only [own, rows]
  rfl

theorem uG_post (g : Game) (n0 : Nat) :
    uG (EnterTF.postMove g n0) = { uG g with evs := (EnterTF.postMove g n0).evs } := by
  have h1 := revealAll_ls (RevealLoop.leftDown g) g
  have h2 := revealAll_20 (RevealLoop.leftDown g) g
  have h3 := (revealAll_stickers (RevealLoop.leftDown g) g).1
  unfold uG EnterTF.postMove RevealLoop.revealAll
  simp only [h1, h2, h3, revealAll_counterStamps, revealAll_levelGrants]

private theorem post_holders (g : Game) (n0 : Nat) (r : List Int) :
    StickerTrace.holder (EnterTF.postMove g n0).evs r = StickerTrace.holder g.evs r :=
  (revealAll_stickers (RevealLoop.leftDown g) g).2 r

/-- Revealing a departed face-down card leaves the layer pass unchanged. -/
theorem kwP6_post (g : Game) (n0 : Nat) (o : GO) : kwP6 (EnterTF.postMove g n0) o = kwP6 g o := by
  have pass : UNow.uNow g.tbase (EnterTF.postMove g n0) o = UNow.uNow g.tbase g o := by
    rw [uNow_view, uG_post,
      uNow_events g.tbase (uG g) o (EnterTF.postMove g n0).evs (post_holders g n0),
      ← uNow_view]
  unfold kwP6
  rw [keywordBanMask_post g n0 o.p.id]
  exact congrArg (fun view => ((view o.p.id).kwp).filter fun v => !(keywordBanMask g o.p.id).testBit v.1) pass

theorem wardCosts_post (g : Game) (n0 : Nat) (o : GO) : wardCosts (EnterTF.postMove g n0) o = wardCosts g o := by
  unfold wardCosts; rw [kwP6_post]

/-- Ending expired effects commutes with restricting the game to the layer pass inputs. -/
theorem uG_phEnd (g : Game) : uG (GameValidAll.phEnd g) = GameValidAll.phEnd (uG g) := rfl

theorem uG_phEnd_post (g : Game) (n0 : Nat) :
    uG (GameValidAll.phEnd (EnterTF.postMove g n0)) =
      { uG (GameValidAll.phEnd g) with evs := (EnterTF.postMove g n0).evs } := by
  rw [uG_phEnd, uG_post, uG_phEnd]
  rfl

theorem wardCosts_phpost (g : Game) (n0 : Nat) (o : GO) :
    wardCosts (GameValidAll.phEnd (EnterTF.postMove g n0)) o = wardCosts (GameValidAll.phEnd g) o := by
  have pass : UNow.uNow g.tbase (GameValidAll.phEnd (EnterTF.postMove g n0)) o =
      UNow.uNow g.tbase (GameValidAll.phEnd g) o := by
    rw [uNow_view, uG_phEnd_post,
      uNow_events g.tbase (uG (GameValidAll.phEnd g)) o (EnterTF.postMove g n0).evs
        (post_holders g n0), ← uNow_view]
  unfold wardCosts kwP6
  have mask : keywordBanMask (GameValidAll.phEnd (EnterTF.postMove g n0)) o.p.id =
      keywordBanMask (GameValidAll.phEnd g) o.p.id := keywordBanMask_post g n0 o.p.id
  rw [mask]
  exact congrArg (fun view =>
    (((view o.p.id).kwp.filter (fun v => !(keywordBanMask g o.p.id).testBit v.1)).filter
      (fun v => v.1 == Flag.ward)).map (·.2)) pass

private theorem wardCosts_ph_append (g : Game) (es : List Event) (o : GO)
    (keeps : ∀ e ∈ es, ∀ i, StickerTrace.followMove i e = i) :
    wardCosts (GameValidAll.phEnd { g with evs := g.evs ++ es }) o =
      wardCosts (GameValidAll.phEnd g) o := by
  have pass := uNow_events g.tbase (GameValidAll.phEnd g) o (g.evs ++ es)
    (fun r => StickerTrace.holder_append g.evs es r keeps)
  unfold wardCosts kwP6
  exact congrArg (fun view =>
    (((view o.p.id).kwp.filter (fun v => !(keywordBanMask g o.p.id).testBit v.1)).filter
      (fun v => v.1 == Flag.ward)).map (·.2)) pass

private theorem targets_keep_holders (x : Nat × Nat) (ix ctl : Nat) (ts : List Tgt) :
    ∀ e ∈ ts.map (tgtEv x ix ctl), ∀ i, StickerTrace.followMove i e = i := by
  intro e mem i
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
  cases t <;> rfl

private theorem move_targets_keep_holders (tgt m pre post) :
    ∀ e ∈ tgtEvs tgt m pre post, ∀ i, StickerTrace.followMove i e = i := by
  unfold tgtEvs
  split
  · split
    · split
      · split
        · exact targets_keep_holders _ _ _ _
        · split
          · exact targets_keep_holders _ _ _ _
          · simp
      · simp
    · simp
  · simp

private theorem announced_targets_keep_holders (tgt legal s) :
    ∀ e ∈ annEvs tgt legal s, ∀ i, StickerTrace.followMove i e = i := by
  intro e mem
  obtain ⟨entry, _, has⟩ := List.mem_flatMap.mp mem
  split at has
  · exact targets_keep_holders _ _ _ _ e has
  · simp at has

private theorem announced_events_keep_holders (tgt legal s) :
    ∀ e ∈ annEvs tgt legal s ++ triggerDilemmaEvents s, ∀ i, StickerTrace.followMove i e = i := by
  intro e mem i
  rcases List.mem_append.mp mem with target | dilemma
  · exact announced_targets_keep_holders tgt legal s e target i
  · exact triggerDilemma_keeps_holders s e dilemma i

private theorem reveal_fold_keeps_range_rows : ∀ (objects : List Nat) (g : Game),
    (objects.foldl RevealLoop.revealOne g).ext combatRangeTag = g.ext combatRangeTag
  | [], _ => rfl
  | object :: objects, g => by
    rw [List.foldl_cons, reveal_fold_keeps_range_rows]
    unfold RevealLoop.revealOne
    split <;> simp [Ext.put, Ext.emit, RevealLoop.revTag]

private theorem ward_observation_range (g : Game) (start controller target : Nat) :
    combatSeatInRange (phEnd (EnterTF.postMove g start)) controller target =
      combatSeatInRange g controller target := by
  have rows : (RevealLoop.revealAll g).ext combatRangeTag = g.ext combatRangeTag :=
    reveal_fold_keeps_range_rows _ _
  simp [combatSeatInRange, combatRange, combatRangeRing, phEnd, EnterTF.postMove, rows,
    liveCombatRangeRing, -combatRangeTag]

theorem ward_in_loop (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (x : Nat × Nat) (o : GO) (k : Nat)
    (hm : putsTgt m = true)
    (hs : (capply R ctr cpy dest tgt legal X m cc).c.ps.s.stack = x :: cc.c.ps.s.stack)
    (hev : cc.c.ps.s.g.evs.length ≤ (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g.evs.length)
    (ht : Tgt.obj o.p.id ∈ (putTs tgt (capply R ctr cpy dest tgt legal X m cc) x).2)
    (ho : o ∈ (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g.objs) (hb : onBf o = true)
    (within : combatSeatInRange (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g
      o.p.ctrl cc.c.ps.holder = true)
    (hc : cc.c.ps.holder ≠ o.p.ctrl) (hno : ∀ e, R.tonce (o.p.id, wardKey e k) = false)
    (hk : k ∈ wardCosts (GameValidAll.phEnd (capply R ctr cpy dest tgt legal X m cc).c.ps.s.g) o)
    (present : let moved := capply R ctr cpy dest tgt legal X m cc
      let announced := annW tgt legal (tchPrune R.trinst (withEvs moved (moveEvents tgt m cc moved)))
      waitingControllerPresent (fcRound R ctr cpy dest tgt legal X ap cc announced).c.ps.s.g o.p.ctrl = true)
    (hwl : ∀ g e, (capply R ctr cpy dest tgt legal X m cc).c.ps.s.wlegal g (o.p.id, wardKey e k) = true)
    (hwi : ∀ g e, (capply R ctr cpy dest tgt legal X m cc).c.ps.s.wif (o.p.id, wardKey e k) g = true) :
    (o.p.id, wardKey (ecode (x.1, (putTs tgt (capply R ctr cpy dest tgt legal X m cc) x).1)) k) ∈
      (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.stack := by
  have noDamage := fun before after => moveExcessEvents_no_cast_or_activation m before after hm
  unfold fcAct fcAfterMove
  simp only [moveEvents, noDamage, List.append_nil]
  refine fcAgain_keeps _ _ _ _ _ _ _ _ _ _ ?_ (ward_not_bad _ _ _ _ (by simp [isWard, wardKey, wardRaw]; omega))
  unfold fcRound
  rw [check_stack]; unfold siegePriorityWindow
  simp only [moveEvents, noDamage, List.append_nil] at present
  generalize capply R ctr cpy dest tgt legal X m cc = c1 at *
  refine window_puts R.abil _ _ _ ⟨o.p.ctrl, (o.p.id, wardKey (ecode (x.1, (putTs tgt c1 x).1)) k)⟩ ?_ present (fun g => hwl g _)
  have he := List.mem_append_left
    (castCompletionEvents m cc c1 ++
      (expenditureEvents (castCompletionEvents m cc c1) cc.c c1.c ++
        castDilemmaEvents (castCompletionEvents m cc c1) c1.c.ps.s.g))
    (tgtEvs_obj tgt m cc c1 x hm hs o.p.id ht)
  simp only [syncSiegePending, trigC, annW, withEvs, setGame, tchPrune, List.mem_append]
  refine .inr (.inl (List.mem_filter.mpr ⟨trigNew_keeps _ _ _ _ _ _ _ ?_ (hno _), by simpa using hwi _ _⟩))
  refine List.mem_flatMap.mpr ⟨_, ?_, KwColour.ward_fires R.abil _ _ x.1 _ _ o k ho hb hc (by
    rw [wardCosts_phpost _ cc.c.ps.s.g.evs.length]
    rw [List.append_assoc]
    rw [wardCosts_ph_append c1.c.ps.s.g _ o (by
      intro e mem i
      rcases List.mem_append.mp mem with move | announcements
      · rcases List.mem_append.mp move with regular | madness
        · rcases List.mem_append.mp regular with targets | counts
          · rcases List.mem_append.mp targets with target | completed
            · exact move_targets_keep_holders tgt m cc c1 e target i
            · rcases List.mem_append.mp completed with cast | expenditure
              · obtain ⟨_, _, _, rfl⟩ := castCompletionEvents_onlyCast m cc c1 e cast
                rfl
              · rcases List.mem_append.mp expenditure with paid | dilemma
                · exact expenditure_keeps_holders _ _ _ e paid i
                · exact castDilemma_keeps_holders _ _ e dilemma i
          · obtain ⟨_, _, _, _, rfl, _⟩ := blockCountEvents_are_count_changes _ _ _ counts
            rfl
        · obtain ⟨_, rfl⟩ := activationMadnessEvents_ext _ _ _ _ madness
          rfl
      · exact announced_events_keep_holders tgt legal _ e announcements i)]
    exact hk) (by rw [ward_observation_range]; exact within)⟩
  apply triggerEvents_of_recent
  simp only [GameValidAll.phEnd]
  refine PostMoveLoop.mem_drop_post _ _ _ _ ?_
  rw [List.append_assoc, List.drop_append_of_le_length hev]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))

/-- THEOREM (603.3d + 115.10 + 702.21a): a triggered ability w logged since the last announcement
(offset j) targeting a permanent o with ward k controlled by an opponent of w's controller announces
that target with its OWN entry id, and the ward trigger naming exactly that entry is on the stack
after the announcement round -/
theorem ward_on_trigger (R ctr cpy dest tgt legal X ap) (c3 : CC) (w : Waiting (Nat × Nat)) (j : Nat) (o : GO) (k : Nat)
    (hl : (w, j) ∈ newW c3.c.ps.s)
    (ht : Tgt.obj o.p.id ∈ wch tgt (tchPrune R.trinst c3).c.ps.s (c3.c.ps.s.ann + j) w)
    (ho : o ∈ c3.c.ps.s.g.objs) (hb : onBf o = true)
    (within : combatSeatInRange c3.c.ps.s.g o.p.ctrl w.ctrl = true)
    (hc : w.ctrl ≠ o.p.ctrl) (hno : ∀ e, R.tonce (o.p.id, wardKey e k) = false)
    (hk : k ∈ wardCosts (GameValidAll.phEnd c3.c.ps.s.g) o)
    (hok : trigOK (wtg tgt (tchPrune R.trinst c3).c.ps.s (c3.c.ps.s.ann + j) w) legal c3.c.ps.s.g w = true)
    (present : waitingControllerPresent (fcAgain R ctr cpy dest tgt legal X ap c3).c.ps.s.g o.p.ctrl = true)
    (hwl : ∀ g e, c3.c.ps.s.wlegal g (o.p.id, wardKey e k) = true)
    (hwi : ∀ g e, c3.c.ps.s.wif (o.p.id, wardKey e k) g = true) :
    (o.p.id, wardKey (ecode (w.ab.1, c3.c.ps.s.efresh + j + 1)) k) ∈ (fcAgain R ctr cpy dest tgt legal X ap c3).c.ps.s.stack := by
  have he := annEvs_obj tgt legal (tchPrune R.trinst c3).c.ps.s w j hl o.p.id ht hok
  unfold fcAgain fcRound
  rw [check_stack]; unfold siegePriorityWindow
  refine window_puts R.abil _ _ _ ⟨o.p.ctrl, (o.p.id, wardKey (ecode (w.ab.1, c3.c.ps.s.efresh + j + 1)) k)⟩ ?_ present (fun g => hwl g _)
  simp only [syncSiegePending, trigC, annW, withEvs, setGame, tchPrune, List.mem_append]
  refine .inr (.inl (List.mem_filter.mpr ⟨trigNew_keeps _ _ _ _ _ _ _ ?_ (hno _), by simpa using hwi _ _⟩))
  refine List.mem_flatMap.mpr ⟨_, ?_, KwColour.ward_fires R.abil _ _ w.ab.1 _ _ o k ho hb hc (by
    rw [wardCosts_phpost _ c3.c.ps.s.g.evs.length]
    rw [wardCosts_ph_append c3.c.ps.s.g _ o (announced_events_keep_holders tgt legal _)]
    exact hk) (by rw [ward_observation_range]; exact within)⟩
  apply triggerEvents_of_recent
  simp only [GameValidAll.phEnd]
  refine PostMoveLoop.mem_drop_post _ _ _ _ ?_
  rw [List.drop_left]; exact List.mem_append_left _ he

/-- R33 (b): sacrifices only append events -/
theorem sacSelf_evs (g : Game) (i : Nat) : g.evs.length ≤ (sacSelf g i true).evs.length := by
  simp only [sacSelf]; split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · simp only [dropCeased, moveBf]; split <;> simp

theorem sacAll_evs : ∀ (l : List Nat) (g : Game), g.evs.length ≤ (sacAll g l).evs.length
  | [], _ => Nat.le_refl _
  | i :: l, g => Nat.le_trans (sacSelf_evs g i) (sacAll_evs l _)

/-- casting only appends events -/
theorem cast_evs (cost sorc mn) (c : CS) (pl i : Nat) :
    c.ps.s.g.evs.length ≤ (Gm.cast cost sorc mn c pl i).ps.s.g.evs.length := by
  unfold Gm.cast; split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · simp [toStack]

set_option maxHeartbeats 800000 in
/-- THEOREM (702.21a in the loop): a spell cast targeting a permanent with ward k controlled by an
opponent of the caster puts that ward trigger on the stack at the cast's trigger window -/
theorem ward_on_cast (R ctr cpy dest tgt legal X ap) (pl i : Nat) (cc : CC) (x : Nat × Nat) (o : GO) (k : Nat)
    (hs : (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.stack = x :: cc.c.ps.s.stack)
    (hsp : isSpell x = true) (ht : Tgt.obj o.p.id ∈ tgt x)
    (ho : o ∈ (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.g.objs) (hb : onBf o = true)
    (within : combatSeatInRange (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.g
      o.p.ctrl cc.c.ps.holder = true)
    (hc : cc.c.ps.holder ≠ o.p.ctrl) (hno : ∀ e, R.tonce (o.p.id, wardKey e k) = false)
    (hk : k ∈ wardCosts (GameValidAll.phEnd (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.g) o)
    (present : let moved := capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc
      let announced := annW tgt legal (tchPrune R.trinst (withEvs moved (moveEvents tgt (CMove.t (.base (.cast pl i))) cc moved)))
      waitingControllerPresent (fcRound R ctr cpy dest tgt legal X ap cc announced).c.ps.s.g o.p.ctrl = true)
    (hwl : ∀ g e, (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.wlegal g (o.p.id, wardKey e k) = true)
    (hwi : ∀ g e, (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.wif (o.p.id, wardKey e k) g = true) :
    (o.p.id, wardKey (ecode (x.1, 0)) k) ∈ (fcAct R ctr cpy dest tgt legal X ap (.t (.base (.cast pl i))) cc).c.ps.s.stack :=
  by
    let before := (costIn cc).c
    let casted := Gm.cast R.cost R.sorc R.main before pl i
    have hcast : before.ps.s.g.evs.length ≤ casted.ps.s.g.evs.length :=
      cast_evs R.cost R.sorc R.main before pl i
    have hcost : before.ps.s.g.evs.length ≤ (xsCast R pl before casted).ps.s.g.evs.length := by
      apply xsCast_cases (fun c' => before.ps.s.g.evs.length ≤ c'.ps.s.g.evs.length) R pl before casted hcast
      intro l q e
      exact Nat.le_trans hcast (Nat.le_trans (sacAll_evs l _) (Nat.le_trans (retAll_evs q _) (exGy_evs pl e _)))
    have hmove : before.ps.s.g.evs.length ≤ ((Move.cast pl i).apply R before).ps.s.g.evs.length :=
      Move.cast_cases (fun c' => before.ps.s.g.evs.length ≤ c'.ps.s.g.evs.length) R before pl i
        (Nat.le_refl _) hcost
    have hev : cc.c.ps.s.g.evs.length ≤
        (capply R ctr cpy dest tgt legal X (CMove.t (.base (.cast pl i))) cc).c.ps.s.g.evs.length := by
      simpa only [capply, pays, Bool.true_eq, ite_true, costOut, CMove.apply, prune, pruneRegenerated, absorbM, absorbR,
        absorb, absorbA, absorbB, keepPriorAttackers, retireWalkerControlTargets, pruneChangedCreatureControllers,
        logC, setGame, CMove.apply0, TMove.applyT,
        TMove.apply, declEvs, List.append_nil, ite_self, before, costIn] using hmove
    have h := ward_in_loop R ctr cpy dest tgt legal X ap (CMove.t (.base (.cast pl i))) cc x o k rfl hs hev (by simp [putTs, hsp, ht]) ho hb within hc hno hk present hwl hwi
    simpa [putTs, hsp] using h

end CR.TargetEvents
