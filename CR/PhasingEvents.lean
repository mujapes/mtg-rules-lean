import CR.PhasingLoop
/-!
# 702.26j/d: phasing triggers no zone-change or attach/unattach abilities (R32) — a LEAF

The untap step's phasing event (GameValidAllP1.phStep) logs exactly one `phasedOut` event per
permanent phasing out and nothing else (PhasingLoop.phStep_evs). So:
* 702.26d: no zone-change event (zone-change triggers don't trigger) — no_zone_event
* 702.26j: no attach/unattach event (abilities that trigger on becoming attached/unattached don't
  trigger when an Aura/Equipment phases in or out with its host) — no_unattach_event
* 702.26m: a skipped untap step has no phasing event (Phasing.phaseEvent_skip) — skip_none
-/
namespace CR.PhasingEvents
open CR CR.Gm CR.GameValidAll CR.PhasingLoop

theorem new_events (ap : Nat) (g : Game) (e : Event) (he : e ∈ (phStep ap g).evs) (hn : e ∉ g.evs) :
    ∃ i, e = Event.phasedOut i := by
  rw [phStep_evs] at he
  rcases List.mem_append.mp he with h | h
  · exact absurd h hn
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact ⟨i, rfl⟩

/-- THEOREM (702.26d): the phasing event logs no zone change -/
theorem no_zone_event (ap : Nat) (g : Game) (o n : Nat) (f t : Zone) (he : Event.zone o n f t ∈ (phStep ap g).evs) :
    Event.zone o n f t ∈ g.evs := by
  by_cases hn : Event.zone o n f t ∈ g.evs
  · exact hn
  · obtain ⟨i, h⟩ := new_events ap g _ he hn; cases h

/-- THEOREM (702.26j): the phasing event logs no unattachment (and no other event but phasedOut) -/
theorem no_unattach_event (ap : Nat) (g : Game) (o h : Nat) (he : Event.unattached o h ∈ (phStep ap g).evs) :
    Event.unattached o h ∈ g.evs := by
  by_cases hn : Event.unattached o h ∈ g.evs
  · exact hn
  · obtain ⟨i, e⟩ := new_events ap g _ he hn; cases e

/-- THEOREM (702.26m): if the untap step is skipped, the phasing event does not happen -/
theorem skip_none (hasPh) (g : Game) (pl : Nat) : phaseEvent hasPh true g pl = g := phaseEvent_skip hasPh g pl

end CR.PhasingEvents
