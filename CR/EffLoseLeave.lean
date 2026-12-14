import CR.EffWinLose
import CR.GameLeaveAll
set_option linter.deprecated false
/-!
# 104.3e / 104.5 / 800.4a: a player made to lose by an effect leaves the game (R39)

`EffI.lose` sets the lost flag; the loop's purge (GameLeaveAll.purgeAll, run after every input by
`lstep` via `purgeFC`) reads that flag (`lostAt`), so after the next window none of the loser's
objects remain. The SBA "lost" event (Game.lostEvs) is keyed on `SB.loses`, which requires
`!p.lost`; R40 (GAPS 353): `loseRun` itself emits `loseEvs`, one `Event.lost` per newly lost player.
-/
namespace CR.EffLoseLeave
open CR CR.Gm CR.GameValid CR.GameLeaveAll

/-- the effect's loser is seen as lost by the 800.4a purge -/
theorem lose_lostAt (who : Game → List Nat) (g : Game) (q : Nat) (hq : q ∈ who g) (hl : q < g.pls.length) :
    lostAt ((EffI.lose who).run g) q = true := by
  obtain ⟨p, hp⟩ : ∃ p, g.pls[q]? = some p := ⟨g.pls[q], List.getElem?_eq_getElem hl⟩
  simp [lostAt, EffWinLose.lose_lost who g q hq p hp]

/-- 800.4a: after the purge of a state whose game came from `EffI.lose`, the loser owns nothing -/
theorem lose_leaves (who : Game → List Nat) (g : Game) (s : WG) (hs : s.g = (EffI.lose who).run g)
    (q : Nat) (hq : q ∈ who g) (hl : q < g.pls.length) :
    ∀ o ∈ (purgeAll s).g.objs, o.owner ≠ q :=
  purgeAll_clean s q (hs ▸ lose_lostAt who g q hq hl)


/-- 104.5: either a loss or a global draw uses the same departure
cleanup, without turning a drawn player's result into a loss. -/
theorem draw_leaves (s : WG) (q : Nat) (hq : q < s.g.pls.length)
    (hd : EffWinLose.globalDraw s.g = true) :
    ∀ o ∈ (purgeAll s).g.objs, o.owner ≠ q := by
  apply purgeAll_clean
  simp [lostAt, List.getElem?_eq_getElem hq, hd]

/-- 603.10f (R40): the effect emits `Event.lost q` iff q is in range, in `who g`, and not already lost -/
theorem lose_event_iff (who : Game → List Nat) (g : Game) (q : Nat) :
    Event.lost q ∈ ((EffI.lose who).run g).sevs ↔
      Event.lost q ∈ g.sevs ∨ (q ∈ who g ∧ ∃ p, g.pls[q]? = some p ∧ p.lost = false) := by
  show Event.lost q ∈ g.sevs ++ loseEvs who g ↔ _
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · right
      simp only [loseEvs, List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨k, ⟨hk, hc⟩, he⟩ := h
      cases he
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      rw [List.getElem?_eq_getElem hk] at hc
      exact ⟨hc.1, g.pls[q]'hk, List.getElem?_eq_getElem hk, by simpa using hc.2⟩
  · rintro (h | ⟨hq, p, hp, hl⟩)
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ ?_
      have hk := (List.getElem?_eq_some_iff.1 hp).1
      simp only [loseEvs, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨q, ⟨hk, by simp [hq, hp, hl]⟩, rfl⟩

/-- 603.10f (R40): an already-lost player gets no new lost event from the effect -/
theorem lose_no_event_lost (who : Game → List Nat) (g : Game) (q : Nat) (p : SB.Pl) (hp : g.pls[q]? = some p)
    (h : p.lost = true) (hn : Event.lost q ∉ g.sevs) : Event.lost q ∉ ((EffI.lose who).run g).sevs := by
  rw [lose_event_iff]; rintro (h' | ⟨_, p', hp', hl⟩)
  · exact hn h'
  · rw [hp] at hp'; cases hp'; simp [h] at hl

/-- R40: the new events are exactly `loseEvs` appended; objects unchanged -/
theorem lose_sevs_objs (who : Game → List Nat) (g : Game) :
    ((EffI.lose who).run g).sevs = g.sevs ++ loseEvs who g ∧ ((EffI.lose who).run g).objs = g.objs := ⟨rfl, rfl⟩

end CR.EffLoseLeave
