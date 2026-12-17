import CR.GameValidAll
/-!
# Delayed trigger durations end (603.7b, 611.2a/b, 514.2)

A delayed trigger (WG.dels) has a duration `DDur`: `once` (603.7b, gone after it triggers),
`game` (611.2a: no end stated), `eot` ("this turn": over once a cleanup happened since it was
created, Game.cleanups, 514.2) or `while c` ("for as long as", 611.2b; `tie o` = o on the
battlefield, 400.7). trigC and begT fire only triggers within their duration and drop the rest.
-/

namespace CR.DelayExpire
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 514.2: a "this turn" delayed trigger created before a cleanup is over after it -/
theorem cleanup_ends_eot (g : Game) (d : DT) (he : d.dur = .eot) (ht : d.tag = g.cleanups) :
    DT.alive (cleanupG g) d = false := by
  simp [DT.alive, he, cleanupG, ht]

/-- 611.2a: a delayed trigger with no end stated is never over -/
theorem game_alive (g : Game) (d : DT) (h : d.dur = .game) : DT.alive g d = true := by
  simp [DT.alive, h]

/-- 611.2b/514.2: after any accepted move, every delayed trigger left is still within its duration -/
theorem trigC_dels_alive (abil fx once pre) (cc : CC) :
    ∀ d ∈ (trigC abil fx once pre cc).c.ps.s.dels, DT.alive cc.c.ps.s.g d = true := by
  intro d h; simp only [trigC, List.mem_filter, Bool.and_eq_true] at h; exact h.2.2

/-- 611.2b/514.2: after a step begins, every delayed trigger left is within its duration -/
theorem begT_dels_alive (abil p) (s : WG) {fx once mo} : ∀ d ∈ (begT abil p s fx once mo).dels, DT.alive s.g d = true := by
  intro d h; simp only [begT, List.mem_filter] at h; exact h.1.2

/-- THEOREM (603.7b/611.2b): an expired delayed trigger never fires. Every delayed trigger
that adds a waiting ability in trigC is in WG.dels and within its duration before the move, or
was created by this very move (fresh uid, 603.7a) and is within its duration after it -/
theorem trigC_fires_only_alive (abil fx once pre) (cc : CC) (w : Waiting (Nat × Nat))
    (hw : w ∈ (trigC abil fx once pre cc).c.ps.s.pend) (hn : w ∉ cc.c.ps.s.pend)
    (noState : w ∉ stateTriggerWaits cc.c.ps.s
      (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)))
    (hc : w ∉ collect abil pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) (triggerEvents pre (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)))) :
    ∃ d, ((d ∈ cc.c.ps.s.dels ∧ DT.alive pre d = true) ∨
          (d ∈ numb cc.c.ps.s.dfresh cc.c.ps.s.g.dnew ∧ DT.alive cc.c.ps.s.g d = true)) ∧
      w ∈ dfire d (devs (GameValidAll.phEnd (EnterTF.postMove cc.c.ps.s.g pre.evs.length)) pre.evs.length d) := by
  simp only [trigC, List.mem_append] at hw
  rcases hw with hw | hw | hw | hw
  · exact absurd hw hn
  · exact absurd (trigNew_sub _ _ _ _ _ _ w (List.mem_filter.mp hw).1) hc
  · obtain ⟨d, hd, hf⟩ := List.mem_flatMap.mp (multT_sub _ _ _ _ w hw)
    rw [List.mem_append, List.mem_filter, List.mem_filter] at hd; exact ⟨d, hd, hf⟩
  · exact absurd hw noState

/-- THEOREM (603.7b/611.2b): the same for the step-begin event (and the events of the step's
turn-based action, R31 mo; extra-trigger copies and once-each-turn removal, R31, add nothing new) -/
theorem begT_fires_only_alive (abil p) (s : WG) {fx once mo} (w : Waiting (Nat × Nat))
    (hw : w ∈ (begT abil p s fx once mo).pend) (hn : w ∉ s.pend)
    (hc : w ∉ collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo)) :
    ∃ d ∈ s.dels, DT.alive s.g d = true ∧ w ∈ dfire d (Event.begin (stepCode p.step) p.active :: mo) := by
  simp only [begT, List.mem_append] at hw
  rcases hw with hw | hw
  · exact absurd hw hn
  · rcases List.mem_append.mp (multT_sub _ _ _ _ w hw) with hw | hw
    · exact absurd hw hc
    · obtain ⟨d, hd, hf⟩ := List.mem_flatMap.mp hw
      rw [List.mem_filter] at hd; exact ⟨d, hd.1, hd.2, hf⟩

/-- a delayed trigger whose duration is over is dropped at the next step begin -/
theorem over_dropped (abil p) (s : WG) {fx once mo} (d : DT) (ha : DT.alive s.g d = false) :
    d ∉ (begT abil p s fx once mo).dels := by
  intro h; have := begT_dels_alive abil p s d h; rw [ha] at this; cases this

/-- a tied trigger whose object is not on the battlefield is over -/
theorem tie_gone_over (g : Game) (d : DT) (o : Nat) (ht : d.dur = .tie o)
    (hg : g.objs.any (fun x => x.p.id == o && onBf x) = false) : DT.alive g d = false := by
  have h2 : (liveObjs g).any (fun x => x.p.id == o && x.zone == .battlefield) = false := by
    simp only [List.any_eq_false] at hg ⊢; intro x hx; simpa [onBf] using hg x (List.mem_filter.mp hx).1
  simpa [DT.alive, ht, DDur.tie] using h2

/-- 611.2b: a general "for as long as" duration ends exactly when its condition fails -/
theorem while_alive (g : Game) (d : DT) (c) (h : d.dur = .while c) : DT.alive g d = c (liveObjs g) g.pls := by
  simp only [DT.alive, h]

/-- masking only removes instructions -/
theorem mask_sub (ok okP : Nat → Bool) : ∀ (e : EffI) (t : Tgt), (e.mask ok okP).Acts t → e.Acts t
  | .prims src ps, t, h => by
    simp only [EffI.mask, EffI.Acts, List.mem_flatMap, List.mem_filter] at h ⊢
    obtain ⟨p, ⟨hp, _⟩, ht⟩ := h; exact ⟨p, hp, ht⟩
  | .primsK src ps, t, h => by
    simp only [EffI.mask, EffI.Acts, List.mem_flatMap, List.mem_filter] at h ⊢
    obtain ⟨p, ⟨hp, _⟩, ht⟩ := h; exact ⟨p, hp, ht⟩
  | .leave _ _, t, h | .move _ _, t, h | .tap _ _, t, h | .control _ _, t, h | .desig _ _ _, t, h | .destroy _ _, t, h | .sacrifice _ _, t, h | .animate _, t, h
  | .typeC _ _ _ _ _ _ _ _, t, h | .joinAtk _ _ _, t, h | .attach _ _, t, h | .attachP _ _, t, h
  | .putOnto _ _, t, h | .offerCopy _ _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .putOntoC _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .fromOut _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .bottom _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .arrange _ _ _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .token _, t, h | .tokenOf _, t, h | .emblem _, t, h | .prepareCopy _ _, t, h | .book _ _, t, h | .gen _ _ _ _, t, h | .lose _, t, h | .delay _ _ _ _ _, t, h | .first _ _, t, h => by
    simp [EffI.mask, EffI.Acts] at h
  | .under e _, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢; exact mask_sub ok okP e t h
  | .seq a b, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢
    rcases h with h | h
    · exact .inl (mask_sub ok okP a t h)
    · exact .inr (mask_sub ok okP b t h)
  | .bind e k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢
    rcases h with h | ⟨n, h⟩
    · exact .inl (mask_sub ok okP e t h)
    · exact .inr ⟨n, mask_sub ok okP (k n) t h⟩
  | .choose _ _ _ _ _ _ o, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢
    obtain ⟨i, h⟩ := h; exact ⟨i, mask_sub ok okP (o i) t h⟩
  | .look _ k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢
    obtain ⟨i, h⟩ := h; exact ⟨i, mask_sub ok okP (k i) t h⟩
  | .lookToken _ k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h ⊢
    obtain ⟨i, h⟩ := h; exact ⟨i, mask_sub ok okP (k i) t h⟩

/-- THEOREM (603.7c): the effect a resolving ability with stack key y actually runs (effT: targets
masked over the reference mask) never acts on an object that a fired delayed trigger with key y
referred to and that is no longer in its expected zone -/
theorem ref_gone_untouched (g : Game) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (tgt : (Nat × Nat) → List Tgt) (legal : Tgt → Bool) (y : Nat × Nat) (i : Nat) (z : Zone)
    (hr : (y, i, z) ∈ g.drefs) (hz : g.objs.any (fun x => x.p.id == i && x.zone == z) = false) :
    ¬ (maskTbl (refTbl g tbl) tgt legal y).1.Acts (.obj i) := by
  intro h
  have h1 := mask_sub _ _ _ _ h
  change (refTbl g tbl y).1.Acts (.obj i) at h1
  unfold refTbl at h1
  split at h1
  · simp [EffI.Acts] at h1
  · have h2 := mask_acts (refOk g y) (fun _ => true) (tbl y).1 (.obj i) h1
    simp only [refOk, List.all_eq_true] at h2
    have := h2 _ hr
    simp [hz] at this

/-- 603.7c: references never touch an object that is still where it is expected -/
theorem refOk_here (g : Game) (y : Nat × Nat) (i : Nat)
    (h : ∀ r ∈ g.drefs, r.1 = y → r.2.1 = i → g.objs.any (fun x => x.p.id == i && x.zone == r.2.2) = true) :
    refOk g y i = true := by
  simp only [refOk, List.all_eq_true]
  intro r hr
  by_cases h1 : r.1 = y
  · by_cases h2 : r.2.1 = i
    · simp [h (r) hr h1 h2]
    · simp [h2]
  · simp [h1]

theorem numb_ge_any (k : Nat) (l : List DT) (d : DT) (h : d ∈ numb k l) : k ≤ d.uid := numb_ge k l d h

end CR.DelayExpire
