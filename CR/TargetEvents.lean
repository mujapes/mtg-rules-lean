import CR.KwColour
import CR.GameValidAll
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

theorem tgtEv_inj (x : Nat × Nat) (ctl : Nat) : Function.Injective (tgtEv x ctl) := by
  intro a b h
  cases a <;> cases b <;> simp [tgtEv] at h <;> simp [h]

theorem count_map_tgtEv (x : Nat × Nat) (ctl : Nat) (t : Tgt) : ∀ l : List Tgt,
    (l.map (tgtEv x ctl)).count (tgtEv x ctl t) = l.count t
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.count_cons, count_map_tgtEv x ctl t l]
    have : (tgtEv x ctl a == tgtEv x ctl t) = (a == t) := by
      by_cases e : a = t
      · simp [e]
      · have : tgtEv x ctl a ≠ tgtEv x ctl t := fun h => e (tgtEv_inj _ _ h)
        rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr e]
    rw [this]

/-- THEOREM (115.10, 601.2c/602.2b): a cast or activation that pushed x onto the stack emits one
event per chosen target of x, in the chosen order, controlled by the caster -/
theorem tgtEvs_put (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) :
    tgtEvs tgt m pre post = (tgt x).map (tgtEv x pre.c.ps.holder) := by
  simp [tgtEvs, hm, hs]

/-- THEOREM (115.10): every target chosen gets exactly one event per time it was chosen -/
theorem tgtEvs_count (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (t : Tgt) :
    (tgtEvs tgt m pre post).count (tgtEv x pre.c.ps.holder t) = (tgt x).count t := by
  rw [tgtEvs_put tgt m pre post x hm hs]; exact count_map_tgtEv _ _ _ _

/-- a chosen object target gives its `.target` event -/
theorem tgtEvs_obj (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (i : Nat) (hi : Tgt.obj i ∈ tgt x) :
    Event.target x.1 i pre.c.ps.holder x.2 ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hi, rfl⟩

/-- a chosen player target gives its `.targetPl` event -/
theorem tgtEvs_pl (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (p : Nat) (hp : Tgt.pl p ∈ tgt x) :
    Event.targetPl x.1 p pre.c.ps.holder x.2 ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

/-- THEOREM: moves other than casting/activating emit no cast/activation target events -/
theorem tgtEvs_other (tgt) (m : CMove) (pre post : CC) (hm : putsTgt m = false) :
    tgtEvs tgt m pre post = [] := by simp [tgtEvs, hm]

/-! ## 603.3d triggered abilities announce their targets -/

/-- THEOREM (603.3d + 115.10): each triggered ability w logged since the last announcement gives,
for each target t, exactly as many events as w's entry chose t, summed over the logged copies -/
theorem annEvs_count (tgt legal) (s : WG) (y : Nat × Nat) (ctl : Nat) (t : Tgt) :
    (annEvs tgt legal s).count (tgtEv y ctl t) =
      ((s.plog.drop s.ann).map fun w => (if trigOK tgt legal s.g w then (tgt w.ab).map (tgtEv w.ab w.ctrl) else []).count (tgtEv y ctl t)).sum := by
  unfold annEvs; rw [List.count_flatMap]; rfl

/-- one logged trigger: exactly one event per time each target was chosen -/
theorem annEvs_one (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (hl : s.plog.drop s.ann = [w]) (t : Tgt)
    (hok : trigOK tgt legal s.g w = true) :
    (annEvs tgt legal s).count (tgtEv w.ab w.ctrl t) = (tgt w.ab).count t := by
  rw [annEvs_count, hl]; simp [count_map_tgtEv, hok]

/-- THEOREM: after announcing, nothing is left to announce (no trigger announces twice) -/
theorem annW_done (tgt legal) (cc : CC) : annEvs tgt legal (annW tgt legal cc).c.ps.s = [] := by
  simp [annEvs, annW, withEvs, setGame]

/-- a trigger logged after the last announcement is announced: its object targets give events -/
theorem annEvs_obj (tgt legal) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.plog.drop s.ann) (i : Nat)
    (hi : Tgt.obj i ∈ tgt w.ab) (hok : trigOK tgt legal s.g w = true) : Event.target w.ab.1 i w.ctrl w.ab.2 ∈ annEvs tgt legal s :=
  List.mem_flatMap.mpr ⟨w, hw, by rw [if_pos hok]; exact List.mem_map.mpr ⟨_, hi, rfl⟩⟩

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

theorem window_puts (abil) (n a : Nat) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.pend) :
    w.ab ∈ (window (wsys abil) n a s).stack := by
  have h1 : w ∈ (sbaFix (wsys abil).toSBASys s).pend := by
    refine sbaFix_pres _ (fun s => w ∈ s.pend) ?_ s hw
    intro s hs
    show w ∈ (wstepL abil s).pend
    unfold wstepL; split
    · exact wstep_keeps abil _ w hs
    · exact hs
  show w.ab ∈ putAll n a (chosen _ (sbaFix (wsys abil).toSBASys s).pend) _
  unfold putAll
  apply foldl_push_mem
  exact .inr ⟨w, (apnap_perm n a _).mem_iff.mpr ((chosen_perm _ _).mem_iff.mpr h1), rfl⟩

/-- what the check move does to the stack: the window on the game -/
theorem check_stack (R ctr cpy dest tgt legal X) (n ap : Nat) (cc : CC) :
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X cc).c.ps.s.stack =
      (window (wsys R.abil) n ap cc.c.ps.s).stack := rfl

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
  show y ∈ putAll n a _ _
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
    (window (wsys abil) n a s).plog = s.plog ++ (sbaFix (wsys abil).toSBASys s).pend ∧
    (window (wsys abil) n a s).ann = s.ann := by
  have := sbaFix_log abil s
  show (sbaFix (wsys abil).toSBASys s).plog ++ (sbaFix (wsys abil).toSBASys s).pend = _ ∧ _ = _
  exact ⟨by rw [this.1], this.2⟩

theorem fcAgain_keeps (R ctr cpy dest tgt legal X ap) (cc : CC) (y : Nat × Nat) (hy : y ∈ cc.c.ps.s.stack)
    (hb : y ∉ annBad tgt legal cc.c.ps.s) :
    y ∈ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s.stack :=
  window_keeps R.abil _ _ _ y (dropAll_keep _ y hb _ hy)

/-! ## ward in real loop runs -/

/-- THEOREM (115.10 + 702.21a + 603.3): if a move casts or activates (pushing x, controlled by the
priority holder) and one target of x is a permanent o with ward k whose controller is an opponent
of that player, then after the input (its trigger rounds and windows) the ward trigger naming x
with cost k is on the stack. `hev`: the move kept the events it found (moves only append). -/
theorem ward_in_loop (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (x : Nat × Nat) (o : GO) (k : Nat)
    (hm : putsTgt m = true)
    (hs : (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.stack = x :: cc.c.ps.s.stack)
    (hev : cc.c.ps.s.g.evs.length ≤ (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs.length)
    (ht : Tgt.obj o.p.id ∈ tgt x)
    (ho : o ∈ (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.objs) (hb : onBf o = true)
    (hc : cc.c.ps.holder ≠ o.p.ctrl)
    (hk : k ∈ wardCosts (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g o) :
    (o.p.id, wardKey (ecode x) k) ∈ (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.stack := by
  unfold fcAct
  refine fcAgain_keeps _ _ _ _ _ _ _ _ _ _ ?_ (ward_not_bad _ _ _ _ (by simp [isWard, wardKey, wardRaw]; omega))
  unfold fcRound
  rw [check_stack]
  apply window_puts R.abil _ _ _ ⟨o.p.ctrl, (o.p.id, wardKey (ecode x) k)⟩
  generalize m.apply R ctr cpy dest tgt legal X cc = c1 at *
  have he := tgtEvs_obj tgt m cc c1 x hm hs o.p.id ht
  simp only [trigC, annW, withEvs, setGame, List.mem_append]
  refine .inr (.inl ?_)
  refine List.mem_flatMap.mpr ⟨_, ?_, KwColour.ward_fires R.abil _ _ x.1 _ x.2 o k ho hb hc hk⟩
  rw [List.append_assoc, List.drop_append_of_le_length hev]
  exact List.mem_append_right _ (List.mem_append_left _ he)

/-- THEOREM (603.3d + 115.10 + 702.21a): a triggered ability w that the input's first window puts
on the stack, targeting a permanent o with ward k controlled by an opponent of w's controller,
announces that target, and the ward trigger naming w's entry is on the stack when the input ends.
Stated on the first round's inputs: `c2` = the state handed to the first trigger round, `pre` its
start; o, its ward and control are read on the board after that round (when the target is chosen). -/
theorem ward_on_trigger (R ctr cpy dest tgt legal X ap) (pre c2 : CC) (w : Waiting (Nat × Nat)) (o : GO) (k : Nat)
    (hann : c2.c.ps.s.ann = c2.c.ps.s.plog.length)
    (hw : w ∈ (sbaFix (wsys R.abil).toSBASys (trigC R.abil pre.c.ps.s.g c2).c.ps.s).pend)
    (ht : Tgt.obj o.p.id ∈ tgt w.ab)
    (ho : o ∈ (fcRound R ctr cpy dest tgt legal X ap pre c2).c.ps.s.g.objs) (hb : onBf o = true)
    (hc : w.ctrl ≠ o.p.ctrl)
    (hk : k ∈ wardCosts (fcRound R ctr cpy dest tgt legal X ap pre c2).c.ps.s.g o)
    (hok : trigOK tgt legal (fcRound R ctr cpy dest tgt legal X ap pre c2).c.ps.s.g w = true) :
    (o.p.id, wardKey (ecode w.ab) k) ∈ (fcAgain R ctr cpy dest tgt legal X ap (fcRound R ctr cpy dest tgt legal X ap pre c2)).c.ps.s.stack := by
  generalize hc3 : fcRound R ctr cpy dest tgt legal X ap pre c2 = c3 at *
  have hl : w ∈ c3.c.ps.s.plog.drop c3.c.ps.s.ann := by
    have e := window_logs R.abil R.table.n ap (trigC R.abil pre.c.ps.s.g c2).c.ps.s
    have e3 : c3.c.ps.s = window (wsys R.abil) R.table.n ap (trigC R.abil pre.c.ps.s.g c2).c.ps.s := by
      rw [← hc3]; rfl
    rw [e3, e.1, e.2]
    have : (trigC R.abil pre.c.ps.s.g c2).c.ps.s.ann = (trigC R.abil pre.c.ps.s.g c2).c.ps.s.plog.length := hann
    rw [this, List.drop_left]; exact hw
  have he := annEvs_obj tgt legal c3.c.ps.s w hl o.p.id ht hok
  unfold fcAgain fcRound
  rw [check_stack]
  apply window_puts R.abil _ _ _ ⟨o.p.ctrl, (o.p.id, wardKey (ecode w.ab) k)⟩
  simp only [trigC, annW, withEvs, setGame, List.mem_append]
  refine .inr (.inl ?_)
  refine List.mem_flatMap.mpr ⟨_, ?_, KwColour.ward_fires R.abil _ _ w.ab.1 _ w.ab.2 o k ho hb hc hk⟩
  rw [List.drop_left]; exact he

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

/-- THEOREM (702.21a in the loop): a spell cast targeting a permanent with ward k controlled by an
opponent of the caster puts that ward trigger on the stack at the cast's trigger window -/
theorem ward_on_cast (R ctr cpy dest tgt legal X ap) (pl i : Nat) (cc : CC) (x : Nat × Nat) (o : GO) (k : Nat)
    (hs : ((CMove.t (.base (.cast pl i))).apply R ctr cpy dest tgt legal X cc).c.ps.s.stack = x :: cc.c.ps.s.stack)
    (ht : Tgt.obj o.p.id ∈ tgt x)
    (ho : o ∈ ((CMove.t (.base (.cast pl i))).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.objs) (hb : onBf o = true)
    (hc : cc.c.ps.holder ≠ o.p.ctrl)
    (hk : k ∈ wardCosts ((CMove.t (.base (.cast pl i))).apply R ctr cpy dest tgt legal X cc).c.ps.s.g o) :
    (o.p.id, wardKey (ecode x) k) ∈ (fcAct R ctr cpy dest tgt legal X ap (.t (.base (.cast pl i))) cc).c.ps.s.stack :=
  ward_in_loop R ctr cpy dest tgt legal X ap _ cc x o k rfl hs (cast_evs _ _ _ cc.c pl i) ht ho hb hc hk

end CR.TargetEvents
