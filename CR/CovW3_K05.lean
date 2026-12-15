import CR.KwTrigRes
/-!
# W3 K05: a triggered ability is put on the stack the next time a player would receive priority (603.3)

On the loop every move ends with the 117.5 window: the SBA rounds only add to the waiting list
(wstep appends), then every waiting ability whose trigger can still be put (603.3c) goes on the stack
in APNAP order, on top of what was there (putAll) and the waiting list is emptied. So a
triggered ability collected by a move (KwTrigRes.kt_trigC for the tables, GameValidAll.trigNew_keeps
for printed abilities) is on the stack, above the old stack, when the next player gets priority.
-/
namespace CR.CovW3_K05
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

theorem foldl_push {τ : Type} (l : List (Waiting τ)) : ∀ (st : List τ),
    l.foldl (fun st w => w.ab :: st) st = (l.map (·.ab)).reverse ++ st := by
  induction l with
  | nil => intro st; rfl
  | cons x t ih => intro st; simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.append_assoc]; rfl

/-- THEOREM (603.3, 603.3b): putting the waiting abilities on the stack puts each of them on top of the
old stack (the new part is exactly the waiting abilities, in APNAP order, the active player's lowest) -/
theorem putAll_top {τ : Type} (n active : Nat) (ws : List (Waiting τ)) (st : List τ) (w : Waiting τ) (hw : w ∈ ws) :
    putAll n active ws st = ((apnap n active ws).map (·.ab)).reverse ++ st ∧
    w.ab ∈ ((apnap n active ws).map (·.ab)).reverse := by
  refine ⟨foldl_push _ st, ?_⟩
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨w, (apnap_perm n active ws).mem_iff.mpr hw, rfl⟩)

/-- the SBA rounds only add to the waiting list -/
theorem sbaFix_keeps_pend (abil : GO → List GPat) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.pend) :
    w ∈ (sbaFix (wsys abil).toSBASys s).pend := by
  have key : ∀ t : WG, w ∈ t.pend → w ∈ (wstep abil t).pend := by
    intro t ht
    unfold wstep
    by_cases h : applies t.g = true
    · rw [if_pos h]; exact List.mem_append_left _ ht
    · rw [if_neg h]; exact ht
  refine sbaFix_pres (wsys abil).toSBASys (fun s => w ∈ s.pend) (fun s hs => ?_) s hw
  show w ∈ (wstepL abil s).pend
  unfold wstepL
  by_cases h : applies (lay s.tyOf s.ty s.pt s.g) = true
  · rw [if_pos h]; exact key _ hs
  · rw [if_neg h]; exact hs

/-- THEOREM (603.3, 117.5): after the window, a waiting ability that can still be put (603.3c: wlegal
on the recomputed board) is on the stack, above the stack the window started with, and nothing is
left waiting -/
theorem window_stacks (abil : GO → List GPat) (n active : Nat) (s : WG) (w : Waiting (Nat × Nat)) (hw : w ∈ s.pend)
    (hl : s.wlegal (lay (sbaFix (wsys abil).toSBASys s).tyOf (sbaFix (wsys abil).toSBASys s).ty
      (sbaFix (wsys abil).toSBASys s).pt (sbaFix (wsys abil).toSBASys s).g) w.ab = true) :
    ∃ top, w.ab ∈ top ∧ (window (wsys abil) n active s).stack = top ++ (sbaFix (wsys abil).toSBASys s).stack ∧
      (window (wsys abil) n active s).pend = [] := by
  have hp := sbaFix_keeps_pend abil s w hw
  have hwl : (sbaFix (wsys abil).toSBASys s).wlegal = s.wlegal := by
    refine sbaFix_pres (wsys abil).toSBASys (fun t => t.wlegal = s.wlegal) (fun t ht => ?_) s rfl
    show (wstepL abil t).wlegal = s.wlegal
    unfold wstepL; split
    · unfold wstep; split <;> exact ht
    · exact ht
  have hm : w ∈ (wsys abil).pend (sbaFix (wsys abil).toSBASys s) := by
    show w ∈ chosen _ ((sbaFix (wsys abil).toSBASys s).pend.filter _)
    unfold chosen
    exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨hp, by rw [hwl]; exact hl⟩)
  let key := (wsys abil).orderKey (sbaFix (wsys abil).toSBASys s) n active
  let ordered := orderWaiting key ((wsys abil).pend (sbaFix (wsys abil).toSBASys s))
  have hw' : w ∈ ordered := (List.mergeSort_perm _ _).mem_iff.mpr hm
  refine ⟨(ordered.map Waiting.ab).reverse, List.mem_reverse.mpr (List.mem_map.mpr ⟨w, hw', rfl⟩),
    ?_, rfl⟩
  let st := (sbaFix (wsys abil).toSBASys s).stack
  change ordered.foldl (fun st w => w.ab :: st) st = (ordered.map Waiting.ab).reverse ++ st
  exact foldl_push ordered st

/-- the check move's stack is its window's -/
theorem check_stack (R : Rules) (ctr cpy dest tgt legal X) (n ap : Nat) (c : CC) :
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X c).c.ps.s.stack = (window (wsys R.abil) n ap c.c.ps.s).stack ∧
    ((CMove.t (.check n ap)).apply R ctr cpy dest tgt legal X c).c.ps.s.pend = (window (wsys R.abil) n ap c.c.ps.s).pend := by
  constructor <;> rfl

/-- THEOREM (603.3, 603.2, 117.5 on the loop): in each trigger round of an input (fcRound: the trigger
step, then the 117.5 check), every ability the round's events triggered (in the waiting list after the
trigger step) that can still be put is on the stack, above the stack the check started from, when the
round ends; nothing is left waiting -/
theorem round_stacks (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (pre cc : CC) (w : Waiting (Nat × Nat))
    (hw : w ∈ (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s.pend)
    (hl : let s := (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s
      s.wlegal (lay (sbaFix (wsys R.abil).toSBASys s).tyOf (sbaFix (wsys R.abil).toSBASys s).ty
        (sbaFix (wsys R.abil).toSBASys s).pt (sbaFix (wsys R.abil).toSBASys s).g) w.ab = true) :
    ∃ top, w.ab ∈ top ∧
      (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.stack =
        top ++ (sbaFix (wsys R.abil).toSBASys (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s).stack ∧
      (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.pend = [] := by
  obtain ⟨top, h1, h2, h3⟩ := window_stacks R.abil R.table.n ap _ w hw hl
  refine ⟨top, h1, ?_, ?_⟩
  · unfold fcRound; rw [(check_stack R ctr cpy dest tgt legal X _ _ _).1]; exact h2
  · unfold fcRound; rw [(check_stack R ctr cpy dest tgt legal X _ _ _).2]; exact h3

/-- THEOREM (603.3 with the W3 tables): a triggered keyword or inherent trigger produced by an event
of the move is on the stack when the round ends (given it is not "only once each turn", its
intervening-if holds and it can be put) -/
theorem kt_round_stacks (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (pre cc : CC) (e : Event) (w : Waiting (Nat × Nat))
    (he : e ∈ (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.c.ps.s.g.evs.length)).evs.drop pre.c.ps.s.g.evs.length)
    (hk : w ∈ tabFires (lookIn pre.c.ps.s.g (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.c.ps.s.g.evs.length)) e) e)
    (ho : R.tonce w.ab = false) (hi : cc.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.c.ps.s.g.evs.length)) = true)
    (hl : let s := (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s
      s.wlegal (lay (sbaFix (wsys R.abil).toSBASys s).tyOf (sbaFix (wsys R.abil).toSBASys s).ty
        (sbaFix (wsys R.abil).toSBASys s).pt (sbaFix (wsys R.abil).toSBASys s).g) w.ab = true) :
    ∃ top, w.ab ∈ top ∧
      (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.stack =
        top ++ (sbaFix (wsys R.abil).toSBASys (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s).stack := by
  obtain ⟨top, h1, h2, _⟩ := round_stacks R ctr cpy dest tgt legal X ap pre cc w
    (KwTrigRes.kt_trigC R.abil R.tmore R.tonce _ cc e w he hk ho hi) hl
  exact ⟨top, h1, h2⟩

/-- 405.6a: registering a delayed trigger during an effect leaves the
current stack alone. The new record starts at the current event index. -/
theorem delay_registration (cc : CC) (src controller key : Nat) (options : DOpt)
    (pat : Event → Bool) :
    let g := cc.c.ps.s.g
    let after := setGame ((EffI.delay src controller key options pat).run g) cc.c
    after.ps.s.stack = cc.c.ps.s.stack ∧
      ∃ d, after.ps.s.g.dnew = g.dnew ++ [d] ∧ d.born = g.evs.length := by
  exact ⟨rfl, _, rfl, rfl⟩

/-- 405.6a: an eligible delayed trigger that matches a subsequent event
is collected before the window, while the existing stack is unchanged. -/
theorem delayed_event_pending (abil fx once pre) (cc : CC) (d : DT)
    (w : Waiting (Nat × Nat))
    (alreadyRegistered : d ∈ cc.c.ps.s.dels) (alive : DT.alive pre d = true)
    (fires : w ∈ dfire d (devs (phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) pre.evs.length d))
    (repeatable : once w.ab = false) :
    w ∈ (trigC abil fx once pre cc).c.ps.s.pend ∧
      (trigC abil fx once pre cc).c.ps.s.stack = cc.c.ps.s.stack := by
  refine ⟨?_, rfl⟩
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  refine TrigMulti.more_keeps _ _ w (TrigMulti.onceT_keeps _ _ _ w ?_ (.inl repeatable))
  exact List.mem_flatMap.mpr ⟨d, List.mem_append_left _ (List.mem_filter.mpr ⟨alreadyRegistered, alive⟩), fires⟩

/-- 405.6a: a delayed trigger eligible for announcement is put on
the stack by the priority window after its event has occurred. -/
theorem delayed_round_stacks (R : Rules) (ctr cpy dest tgt legal X)
    (ap : Nat) (pre cc : CC) (d : DT) (w : Waiting (Nat × Nat))
    (registered : d ∈ cc.c.ps.s.dels) (alive : DT.alive pre.c.ps.s.g d = true)
    (fires : w ∈ dfire d
      (devs (phEnd (EnterTF.postMove cc.c.ps.s.g pre.c.ps.s.g.evs.length)) pre.c.ps.s.g.evs.length d))
    (repeatable : R.tonce w.ab = false)
    (legalAtAnnouncement : let s := (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc).c.ps.s
      let after := sbaFix (wsys R.abil).toSBASys s
      s.wlegal (lay after.tyOf after.ty after.pt after.g) w.ab = true) :
    w.ab ∈ (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s.stack := by
  have pending := (delayed_event_pending R.abil R.tmore R.tonce pre.c.ps.s.g cc d w
    registered alive fires repeatable).1
  obtain ⟨top, hw, stack, _⟩ := round_stacks R ctr cpy dest tgt legal X ap pre cc w pending legalAtAnnouncement
  rw [stack]
  exact List.mem_append_left _ hw

end CR.CovW3_K05
