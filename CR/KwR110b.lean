import CR.LookBackAll
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: trigger collection on the real loop function Gm.fires (every event)

* `fires_all` (603.2, 603.2b): on any event that does not look back, EVERY triggered ability whose
  pattern matches, of every object with abilities in the current game, is collected. 603.2b is the
  instance e = `.begin st ap` (a step/phase begins): all "at the beginning of" abilities trigger.
* `fires_ctrl` (603.3a): every collected ability is controlled by the controller of its source
  object as that object is in the game the event is read in (lookIn: before the event for
  look-back events, otherwise now), i.e. at the time it triggered.
* `pw_away_reads_pre` (603.10g): planeswalking away looks back.
-/
namespace CR.KwR110b
open CR CR.Gm

theorem fires_all (abil : GO → List GPat) (pre post : Game) (e : Event) (hf : looksBack e = false)
    (o : GO) (ho : o ∈ post.objs) (ha : hasAbil post o = true) (k : Nat) (p : GPat)
    (hp : (abil o)[k]? = some p) (hth : trigHas post o k = true) (hm : p o e = true)
    (within : triggerEventInRange post o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  unfold fires sourceFires; apply List.mem_append_left
  have hl : lookIn pre post e = post := by simp [lookIn, hf]
  rw [hl]; apply List.mem_flatMap.mpr; refine ⟨o, ho, ?_⟩
  simp only [ha, within, Bool.and_self, if_true]; apply List.mem_append_left; apply List.mem_filterMap.mpr
  have hk : k < (abil o).length := by
    rcases (List.getElem?_eq_some_iff.mp hp) with ⟨h, _⟩; exact h
  exact ⟨k, List.mem_range.mpr hk, by simp [hp, hm, hth]⟩

/-- THEOREM (603.2b): when a step or phase begins, every "at the beginning of" ability matching it triggers -/
theorem begin_all (abil : GO → List GPat) (pre post : Game) (st ap : Nat)
    (o : GO) (ho : o ∈ post.objs) (ha : hasAbil post o = true) (k : Nat) (p : GPat)
    (hp : (abil o)[k]? = some p) (hth : trigHas post o k = true) (hm : p o (.begin st ap) = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post (.begin st ap) :=
  fires_all abil pre post _ rfl o ho ha k p hp hth hm (by simp [triggerEventInRange])

/-- W3: the keyword / inherent tables' triggers carry table keys -/
theorem tab_isKT (g : Game) (e : Event) (w : Waiting (Nat × Nat)) (hw : w ∈ tabFires g e) : isKT w.ab = true := by
  unfold tabFires ktFires gtFires at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · cases hw
    · obtain ⟨j, _, hw⟩ := List.mem_flatMap.mp hw
      split at hw
      · split at hw
        · unfold ktChunk at hw
          obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hw
          obtain ⟨_, _, hv⟩ := List.mem_filterMap.mp hv
          obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hv
          simp only [isKT, Bool.and_eq_true, beq_iff_eq]; exact ⟨by simp only [kwKey, ktBase, wardN]; omega, decide_eq_true (by simp only [kwKey]; omega)⟩
        · cases hw
      · cases hw
  · obtain ⟨j, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · obtain ⟨cx, _, rfl⟩ := List.mem_map.mp hw
      simp only [isKT, Bool.and_eq_true, beq_iff_eq]; exact ⟨by simp only [gtKey, ktBase, wardN]; omega, decide_eq_true (by simp only [gtKey]; omega)⟩
    · cases hw

private theorem cascade_origin (g : Game) (e : Event) (w : Waiting (Nat × Nat))
    (fires : w ∈ cascFires g e) :
    ∃ o ∈ g.objs, w.ctrl = o.p.ctrl ∧ w.ab.1 = o.p.id := by
  unfold cascFires at fires
  split at fires
  · split at fires
    · cases fires
    · obtain ⟨o, member, matched⟩ := List.mem_flatMap.mp fires
      split at matched
      · rw [List.eq_of_mem_replicate matched]
        exact ⟨o, member, rfl, rfl⟩
      · cases matched
  · cases fires

/-- THEOREM (603.3a): a collected trigger's controller is its source object's controller in the
game the trigger event is read in, and the ability is that object's (W3: for an entry that is not from the
keyword / inherent tables, whose controller is trigCtl or the inherent row's, KwTrigGen) -/
theorem fires_ctrl (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ fires abil pre post e) (hk : isKT w.ab = false) :
    ∃ o ∈ (lookIn pre post e).objs ++ post.objs, w.ctrl = o.p.ctrl ∧ w.ab.1 = o.p.id := by
  unfold fires sourceFires at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp h
    exact ⟨o, List.mem_append_left _ ho, sourceFires_origin abil _ e o w hx⟩
  · rcases List.mem_append.mp h with h | h
    · unfold wardFires at h; split at h
      · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp h
        split at hx
        · obtain ⟨_, _, hk⟩ := List.mem_map.mp hx; cases hk; exact ⟨o, List.mem_append_left _ ho, rfl, rfl⟩
        · cases hx
      · cases h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨o, member, controller, source⟩ := cascade_origin _ e w h
        exact ⟨o, List.mem_append_left _ member, controller, source⟩
      · rcases List.mem_append.mp h with regular | entry
        · rw [tab_isKT _ e w regular] at hk; cases hk
        · unfold graveyardEntryFires at entry
          split at entry
          · cases entry
          · split at entry
            · cases entry
            · split at entry
              · cases entry
              · rename_i entrant found
                split at entry
                · rcases List.mem_append.mp entry with printed | keyword
                  · exact ⟨entrant, List.mem_append_right _ (List.mem_of_find?_eq_some found),
                      sourceFires_origin abil post e entrant w printed⟩
                  · rw [tab_isKT post e w (List.mem_append_left _ (List.mem_filter.mp keyword).1)] at hk
                    cases hk
                · split at entry
                  · rcases List.mem_append.mp entry with cascade | keyword
                    · obtain ⟨o, member, controller, source⟩ := cascade_origin post e w cascade
                      exact ⟨o, List.mem_append_right _ member, controller, source⟩
                    · rw [tab_isKT post e w (List.mem_append_left _ (List.mem_filter.mp keyword).1)] at hk
                      cases hk
                  · cases entry

/-- THEOREM (603.10g): abilities that trigger on planeswalking away read the game before the event -/
theorem pw_away_reads_pre (abil : GO → List GPat) (pre post : Game) (pl : Nat) :
    fires abil pre post (.planeswalkAway pl) = fires abil pre pre (.planeswalkAway pl) :=
  LookBack.fires_back abil pre post _ rfl rfl
end CR.KwR110b
