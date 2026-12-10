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
    (hp : (abil o)[k]? = some p) (hm : p o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  unfold fires; apply List.mem_append_left
  have hl : lookIn pre post e = post := by simp [lookIn, hf]
  rw [hl]; apply List.mem_flatMap.mpr; refine ⟨o, ho, ?_⟩
  rw [if_pos ha]; apply List.mem_filterMap.mpr
  have hk : k < (abil o).length := by
    rcases (List.getElem?_eq_some_iff.mp hp) with ⟨h, _⟩; exact h
  exact ⟨k, List.mem_range.mpr hk, by simp [hp, hm]⟩

/-- THEOREM (603.2b): when a step or phase begins, every "at the beginning of" ability matching it triggers -/
theorem begin_all (abil : GO → List GPat) (pre post : Game) (st ap : Nat)
    (o : GO) (ho : o ∈ post.objs) (ha : hasAbil post o = true) (k : Nat) (p : GPat)
    (hp : (abil o)[k]? = some p) (hm : p o (.begin st ap) = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post (.begin st ap) :=
  fires_all abil pre post _ rfl o ho ha k p hp hm

/-- THEOREM (603.3a): a collected trigger's controller is its source object's controller in the
game the trigger event is read in, and the ability is that object's -/
theorem fires_ctrl (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ fires abil pre post e) :
    ∃ o ∈ (lookIn pre post e).objs, w.ctrl = o.p.ctrl ∧ w.ab.1 = o.p.id := by
  unfold fires at hw
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp h
    split at hx
    · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hx
      split at hk
      · split at hk
        · cases hk; exact ⟨o, ho, rfl, rfl⟩
        · cases hk
      · cases hk
    · cases hx
  · rcases List.mem_append.mp h with h | h
    · unfold wardFires at h; split at h
      · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp h
        split at hx
        · obtain ⟨_, _, hk⟩ := List.mem_map.mp hx; cases hk; exact ⟨o, ho, rfl, rfl⟩
        · cases hx
      · cases h
    · unfold cascFires at h; split at h
      · split at h
        · cases h
        · obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp h
          split at hx
          · rw [(List.eq_of_mem_replicate hx)]; exact ⟨o, ho, rfl, rfl⟩
          · cases hx
      · cases h

/-- THEOREM (603.10g): abilities that trigger on planeswalking away read the game before the event -/
theorem pw_away_reads_pre (abil : GO → List GPat) (pre post : Game) (pl : Nat) :
    fires abil pre post (.planeswalkAway pl) = fires abil pre pre (.planeswalkAway pl) :=
  LookBack.fires_back abil pre post _ rfl
end CR.KwR110b
