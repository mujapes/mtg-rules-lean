import CR.GameValidAll
/-!
# Delayed trigger durations end (603.7b, 611.2a/b, 514.2)

A delayed trigger (Game.dels) has a duration `DDur`: `once` (603.7b, gone after it triggers),
`game` (611.2a: no end stated), `eot` ("this turn", ends in cleanup, 514.2) or `tie o`
("for as long as o is on the battlefield", 611.2b; o leaving = it is gone, 400.7).
Expiry happens in the loop: cleanupG drops `eot` ones, trigC drops a `tie` whose object is
gone after the move, begT ignores and drops a `tie` whose object is gone.
-/

namespace CR.DelayExpire
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 514.2: after cleanup no "this turn" delayed trigger is left -/
theorem cleanup_ends_eot_dels (g : Game) : ∀ d ∈ (cleanupG g).dels, d.dur.isEot = false := by
  intro d h; simp only [cleanupG, List.mem_filter] at h; simpa using h.2

/-- 611.2a: lasting delayed triggers without "this turn" survive cleanup -/
theorem cleanup_keeps_other_dels (g : Game) (d : DT) (h : d ∈ g.dels) (he : d.dur.isEot = false) :
    d ∈ (cleanupG g).dels := by
  simp only [cleanupG, List.mem_filter]; exact ⟨h, by simpa using he⟩

/-- 611.2b: after any accepted move, every delayed trigger left is still within its duration -/
theorem trigC_dels_alive (abil pre) (cc : CC) :
    ∀ d ∈ (trigC abil pre cc).c.ps.s.g.dels, DT.alive cc.c.ps.s.g d = true := by
  intro d h; simp only [trigC, List.mem_filter, Bool.and_eq_true] at h; exact h.2.2

/-- 611.2b: after a step begins, every delayed trigger left is within its duration -/
theorem begT_dels_alive (abil p) (s : WG) : ∀ d ∈ (begT abil p s).g.dels, DT.alive s.g d = true := by
  intro d h; simp only [begT, List.mem_filter] at h; exact h.1.2

/-- THEOREM (603.7b/611.2b): an expired delayed trigger never fires. Every delayed trigger
that adds a waiting ability in trigC was within its duration before the move, and lies in dels. -/
theorem trigC_fires_only_alive (abil pre) (cc : CC) (w : Waiting (Nat × Nat))
    (hw : w ∈ (trigC abil pre cc).c.ps.s.pend) (hn : w ∉ cc.c.ps.s.pend)
    (hc : w ∉ collect abil pre cc.c.ps.s.g (cc.c.ps.s.g.evs.drop pre.evs.length)) :
    ∃ d ∈ cc.c.ps.s.g.dels, DT.alive pre d = true ∧
      w ∈ dfire d (devs cc.c.ps.s.g pre.evs.length d) := by
  simp only [trigC, List.mem_append] at hw
  rcases hw with hw | hw | hw
  · exact absurd hw hn
  · exact absurd hw hc
  · obtain ⟨d, hd, hf⟩ := List.mem_flatMap.mp hw
    rw [List.mem_filter] at hd; exact ⟨d, hd.1, hd.2, hf⟩

/-- THEOREM (603.7b/611.2b): the same for the step-begin event -/
theorem begT_fires_only_alive (abil p) (s : WG) (w : Waiting (Nat × Nat))
    (hw : w ∈ (begT abil p s).pend) (hn : w ∉ s.pend)
    (hc : w ∉ collect abil s.g s.g [Event.begin (stepCode p.step) p.active]) :
    ∃ d ∈ s.g.dels, DT.alive s.g d = true ∧ w ∈ dfire d [Event.begin (stepCode p.step) p.active] := by
  simp only [begT, List.mem_append] at hw
  rcases hw with hw | hw | hw
  · exact absurd hw hn
  · exact absurd hw hc
  · obtain ⟨d, hd, hf⟩ := List.mem_flatMap.mp hw
    rw [List.mem_filter] at hd; exact ⟨d, hd.1, hd.2, hf⟩

/-- an expired "this turn" trigger, once cleanup has run, never fires in a later step-begin:
no delayed trigger in the cleaned game is an eot one -/
theorem eot_dead_after_cleanup (abil p) (g : Game) (s : WG) (hs : s.g = cleanupG g)
    (w : Waiting (Nat × Nat)) (hw : w ∈ (begT abil p s).pend) (hn : w ∉ s.pend)
    (hc : w ∉ collect abil s.g s.g [Event.begin (stepCode p.step) p.active]) :
    ∃ d ∈ s.g.dels, d.dur.isEot = false ∧ w ∈ dfire d [Event.begin (stepCode p.step) p.active] := by
  obtain ⟨d, hd, _, hf⟩ := begT_fires_only_alive abil p s w hw hn hc
  exact ⟨d, hd, cleanup_ends_eot_dels g d (hs ▸ hd), hf⟩

/-- a tied trigger whose object is not on the battlefield never fires at a step begin -/
theorem tie_gone_never_fires (abil p) (s : WG) (d : DT) (o : Nat) (ht : d.dur = .tie o)
    (hg : s.g.objs.any (fun x => x.p.id == o && onBf x) = false) :
    d ∉ (begT abil p s).g.dels ∧ ∀ e ∈ s.g.dels.filter (DT.alive s.g), e ≠ d := by
  have ha : DT.alive s.g d = false := by simp only [DT.alive, ht, DDur.tie]; simpa [onBf] using hg
  refine ⟨fun h => ?_, fun e he hed => ?_⟩
  · have := begT_dels_alive abil p s d h; rw [ha] at this; cases this
  · rw [List.mem_filter, hed, ha] at he; cases he.2

/-- 611.2b: a general "for as long as" duration ends exactly when its condition fails -/
theorem while_alive (g : Game) (d : DT) (c) (h : d.dur = .while c) : DT.alive g d = c g.objs g.pls := by
  simp only [DT.alive, h]

/-- masking only removes instructions -/
theorem mask_sub (ok okP : Nat → Bool) : ∀ (e : EffI) (t : Tgt), (e.mask ok okP).Acts t → e.Acts t
  | .prims src ps, t, h => by
    simp only [EffI.mask, EffI.Acts, List.mem_flatMap, List.mem_filter] at h ⊢
    obtain ⟨p, ⟨hp, _⟩, ht⟩ := h; exact ⟨p, hp, ht⟩
  | .leave _ _, t, h | .move _ _, t, h | .tap _ _, t, h | .control _ _, t, h | .animate _, t, h
  | .typeC _ _ _ _ _ _ _, t, h | .joinAtk _ _ _, t, h | .attach _ _, t, h | .attachP _ _, t, h
  | .putOnto _ _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .putOntoC _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .token _, t, h | .book _ _, t, h | .delay _ _ _ _ _, t, h | .first _ _, t, h => by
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

/-- THEOREM (603.7c): the effect a resolving ability with stack key y actually runs (effT: targets
masked over the reference mask) never acts on an object that a fired delayed trigger with key y
referred to and that is no longer in its expected zone -/
theorem ref_gone_untouched (g : Game) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (tgt : (Nat × Nat) → List Tgt) (legal : Tgt → Bool) (y : Nat × Nat) (i : Nat) (z : Zone)
    (hr : (y, i, z) ∈ g.drefs) (hz : g.objs.any (fun x => x.p.id == i && x.zone == z) = false) :
    ¬ (maskTbl (refTbl g tbl) tgt legal y).1.Acts (.obj i) := by
  intro h
  have h1 := mask_sub _ _ _ _ h
  have h2 := mask_acts (refOk g y) (fun _ => true) (tbl y).1 (.obj i) h1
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

end CR.DelayExpire
