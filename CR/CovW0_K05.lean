import CR.GameValidAllP4
/-!
# W0 K05/K27: delayed-trigger creation and "activated this turn" on the machine
-/
namespace CR.CovW0_K05
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (603.7a): a resolving effect creates a delayed triggered ability as one new record whose
birth index is the current length of the event log: only events after its creation can trigger it -/
theorem delay_created (s c k : Nat) (o : DOpt) (p : Event → Bool) (g : Game) :
    ∃ d, ((EffI.delay s c k o p).run g).dnew = g.dnew ++ [d] ∧ d.born = g.evs.length ∧ d.src = s ∧ d.ctrl = c ∧
      ((EffI.delay s c k o p).run g).evs = g.evs := ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- 610.2: the one-shot instruction registers the delayed ability
with a fresh entry id at the next trigger collection. The earlier events
remain outside its observation window. -/
theorem oneShotDelay_registered (cc : CC) (source controller slot : Nat)
    (ref : Option (Nat × Zone)) (pattern : Event → Bool)
    (noEarlierRequests : cc.c.ps.s.g.dnew = [])
    (noReveal : RevealLoop.leftDown cc.c.ps.s.g = []) :
    let g := cc.c.ps.s.g
    let after := (EffI.delay source controller slot ⟨.once, ref⟩ pattern).run g
    let delayed : DT := ⟨controller, source, slot, .once, ref, cc.c.ps.s.dfresh,
      g.cleanups, g.evs.length, pattern⟩
    let collected := trigC (fun _ => []) (fun _ => []) (fun _ => false) g
      { cc with c := setGame after cc.c }
    delayed ∈ collected.c.ps.s.dels ∧ collected.c.ps.s.g.dnew = [] := by
  dsimp only
  let g := cc.c.ps.s.g
  let after := (EffI.delay source controller slot ⟨.once, ref⟩ pattern).run g
  let delay : DT := ⟨controller, source, slot, .once, ref, cc.c.ps.s.dfresh, g.cleanups, g.evs.length, pattern⟩
  let collected := phEnd (EnterTF.postMove after g.evs.length)
  have pending : collected.dnew = [{ delay with uid := 0 }] := by
    change after.dnew = _
    simp [after, delay, EffI.run, noEarlierRequests, g]
  have visible : RevealLoop.revealAll after = after := by
    have unavailable : RevealLoop.leftDown after = RevealLoop.leftDown g := rfl
    simp [RevealLoop.revealAll, unavailable, g, noReveal]
  have unchanged : collected.evs = g.evs := by
    change (RevealLoop.revealAll after).evs = g.evs
    rw [visible]
    rfl
  refine ⟨?_, rfl⟩
  change delay ∈ (cc.c.ps.s.dels ++ numb cc.c.ps.s.dfresh collected.dnew).filter
    (fun d => dleft d (devs collected g.evs.length d) && d.alive collected)
  rw [pending]
  have member : delay ∈ cc.c.ps.s.dels ++ numb cc.c.ps.s.dfresh [{ delay with uid := 0 }] := by
    apply List.mem_append_right
    simp [numb, delay]
  exact List.mem_filter.mpr ⟨member, by simp [dleft, devs, delay, DT.alive, unchanged]⟩

theorem oneShotDelay_fires_once (cc : CC) (pre : Game) (d : DT) (event : Event)
    (registered : d ∈ cc.c.ps.s.dels) (single : d.dur = .once)
    (oldEnough : d.born ≤ pre.evs.length) (matchEvent : d.pat event = true)
    (happened : cc.c.ps.s.g.evs = pre.evs ++ [event])
    (noReveal : RevealLoop.leftDown cc.c.ps.s.g = []) :
    let after := (trigC (fun _ => []) (fun _ => []) (fun _ => false) pre cc).c.ps.s
    (⟨d.ctrl, (d.src, 2 * d.k + 2)⟩ : Waiting (Nat × Nat)) ∈ after.pend ∧
      d ∉ after.dels := by
  dsimp only
  let g := phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)
  have seen : devs g pre.evs.length d = [event] := by
    change (RevealLoop.revealAll cc.c.ps.s.g).evs.drop (max d.born pre.evs.length) = [event]
    simp [RevealLoop.revealAll, noReveal, happened, Nat.max_eq_right oldEnough]
  have fires : (⟨d.ctrl, (d.src, 2 * d.k + 2)⟩ : Waiting (Nat × Nat)) ∈
      dfire d (devs g pre.evs.length d) := by
    simp [dfire, seen, DT.lasting, DDur.isOnce, single, matchEvent]
  have ready : d ∈ cc.c.ps.s.dels.filter (DT.alive pre) := by
    exact List.mem_filter.mpr ⟨registered, by simp [DT.alive, single]⟩
  have member : (⟨d.ctrl, (d.src, 2 * d.k + 2)⟩ : Waiting (Nat × Nat)) ∈
      ((cc.c.ps.s.dels.filter (DT.alive pre)) ++
        ((numb cc.c.ps.s.dfresh g.dnew).filter (DT.alive g))).flatMap
          (fun trigger => dfire trigger (devs g pre.evs.length trigger)) :=
    List.mem_flatMap.mpr ⟨d, List.mem_append_left _ ready, fires⟩
  constructor
  · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    simpa only [multT_none] using member
  · intro pending
    have remains := (Bool.and_eq_true_iff.mp (List.mem_filter.mp pending).2).1
    change dleft d (devs g pre.evs.length d) = true at remains
    simp [dleft, seen, DT.lasting, DDur.isOnce, single, matchEvent] at remains

/-- THEOREM (700.10): when an input activates ability k of src (the stack grows), the loop records
src as the source of an ability activated this turn -/
theorem activated_this_turn (R ctr cpy dest tgt legal X a) (s : FC) (pl src k : Nat) (cs : List Nat) (tg)
    (hd : s.cc.c.ps.stepDone = false)
    (hg : s.cc.c.ps.s.stack.length < (fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg)).cc.c.ps.s.stack.length) :
    (src, k) ∈ (fcstep R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg)).acts := by
  revert hg
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]
  split
  · intro h; exact absurd h (Nat.lt_irrefl _)
  · intro h; simp only [recAct] at h ⊢; rw [if_pos h]; exact List.mem_cons_self
end CR.CovW0_K05
