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
-/
namespace CR.TargetEvents
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.SB

theorem tgtEv_inj (sid ctl : Nat) : Function.Injective (tgtEv sid ctl) := by
  intro a b h
  cases a <;> cases b <;> simp [tgtEv] at h <;> simp [h]

/-- THEOREM (115.10, 601.2c/602.2b): a cast or activation that pushed x onto the stack emits one
event per chosen target of x, in the chosen order, controlled by the caster -/
theorem tgtEvs_put (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) :
    tgtEvs tgt m pre post = (tgt x).map (tgtEv x.1 pre.c.ps.holder) := by
  simp [tgtEvs, hm, hs]

/-- THEOREM (115.10): every target chosen gets exactly one event per time it was chosen -/
theorem tgtEvs_count (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (t : Tgt) :
    (tgtEvs tgt m pre post).count (tgtEv x.1 pre.c.ps.holder t) = (tgt x).count t := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  induction tgt x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have : (tgtEv x.1 pre.c.ps.holder a == tgtEv x.1 pre.c.ps.holder t) = (a == t) := by
      by_cases e : a = t
      · simp [e]
      · have : tgtEv x.1 pre.c.ps.holder a ≠ tgtEv x.1 pre.c.ps.holder t := fun h => e (tgtEv_inj _ _ h)
        rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr e]
    rw [this]

/-- a chosen object target gives its `.target` event -/
theorem tgtEvs_obj (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (i : Nat) (hi : Tgt.obj i ∈ tgt x) :
    Event.target x.1 i pre.c.ps.holder ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hi, rfl⟩

/-- a chosen player target gives its `.targetPl` event -/
theorem tgtEvs_pl (tgt) (m : CMove) (pre post : CC) (x : Nat × Nat) (hm : putsTgt m = true)
    (hs : post.c.ps.s.stack = x :: pre.c.ps.s.stack) (p : Nat) (hp : Tgt.pl p ∈ tgt x) :
    Event.targetPl x.1 p pre.c.ps.holder ∈ tgtEvs tgt m pre post := by
  rw [tgtEvs_put tgt m pre post x hm hs]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

/-- THEOREM: moves other than casting/activating emit no target events -/
theorem tgtEvs_other (tgt) (m : CMove) (pre post : CC) (hm : putsTgt m = false) :
    tgtEvs tgt m pre post = [] := by simp [tgtEvs, hm]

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

/-! ## ward in real loop runs -/

/-- THEOREM (115.10 + 702.21a + 603.3): if a move casts or activates (pushing x, controlled by the
priority holder) and one target of x is a permanent o with ward k whose controller is an opponent
of that player, then after the move (with its trigger collection and window) the ward trigger for
x with cost k is on the stack. `hev`: the move kept the events it found (moves only append). -/
theorem ward_in_loop (R ctr cpy dest tgt legal X ap) (m : CMove) (cc : CC) (x : Nat × Nat) (o : GO) (k : Nat)
    (hm : putsTgt m = true)
    (hs : (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.stack = x :: cc.c.ps.s.stack)
    (hev : cc.c.ps.s.g.evs.length ≤ (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs.length)
    (ht : Tgt.obj o.p.id ∈ tgt x)
    (ho : o ∈ (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.objs) (hb : onBf o = true)
    (hc : cc.c.ps.holder ≠ o.p.ctrl)
    (hk : k ∈ wardCosts (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g o) :
    (o.p.id, wardKey x.1 k) ∈ (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.stack := by
  unfold fcAct
  rw [check_stack]
  apply window_puts R.abil _ _ _ ⟨o.p.ctrl, (o.p.id, wardKey x.1 k)⟩
  generalize m.apply R ctr cpy dest tgt legal X cc = c1 at *
  have he := tgtEvs_obj tgt m cc c1 x hm hs o.p.id ht
  simp only [trigC, withEvs, setGame, List.mem_append]
  refine .inr (.inl ?_)
  refine List.mem_flatMap.mpr ⟨_, ?_, KwColour.ward_fires R.abil _ _ x.1 _ o k ho hb hc hk⟩
  rw [List.drop_append_of_le_length hev]
  exact List.mem_append_right _ he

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
    (o.p.id, wardKey x.1 k) ∈ (fcAct R ctr cpy dest tgt legal X ap (.t (.base (.cast pl i))) cc).c.ps.s.stack :=
  ward_in_loop R ctr cpy dest tgt legal X ap _ cc x o k rfl hs (cast_evs _ _ _ cc.c pl i) ht ho hb hc hk

end CR.TargetEvents
