import CR.GameValidP3
import CR.GameLand
/-!
# 603.2e: "becomes" triggers fire only when the state changes (R23)

The loop's tap events come only from `setTap` (701.26, EffI.tap, tap costs, untap step). A
"becomes tapped/untapped" trigger is an ability whose pattern reads `.tap t on` events.
* 603.2e  no event if the permanent is already in that state (no trigger "because the state
          exists"), so a persisting state never retriggers (tap_event_iff)
* 603.2e  a permanent entering the battlefield tapped emits only its zone event, never a tap
          event (land_no_tap, moveBf_no_tap): "becomes tapped" does not trigger on entering
-/
namespace CR.BecomesEvent
open CR CR.Gm

/-- "whenever [t] becomes tapped (on = true) / untapped (on = false)" as an event pattern -/
def becomes (t : Nat) (on : Bool) (e : Event) : Bool := e == .tap t on

/-- 603.2e: setTap emits a tap event exactly when the tapped status really changes -/
theorem tap_event_iff (g : Game) (t : Nat) (on : Bool) :
    (setTap g t on).evs = g.evs ∨
    ∃ o, findBf g t = some o ∧ o.p.tapped ≠ on ∧ (setTap g t on).evs = g.evs ++ [.tap t on] := by
  cases hf : findBf g t with
  | none => exact Or.inl (by rw [tap_gone g t on hf])
  | some o =>
    by_cases h : o.p.tapped = on
    · exact Or.inl (by rw [tap_same g t on o hf h])
    · by_cases hc : (on && g.costNoTap t) = true
      · exact Or.inl (by simp only [setTap, hf]; rw [if_pos (by simp_all)])
      · exact Or.inr ⟨o, rfl, h, tap_event g t on o hf h (by simpa using hc)⟩

/-- 603.2e: an already-tapped permanent tapped again triggers no "becomes tapped" -/
theorem no_retrigger (g : Game) (t : Nat) (on : Bool) (o : GO) (hf : findBf g t = some o)
    (h : o.p.tapped = on) : ∀ e ∈ (setTap g t on).evs, e ∈ g.evs := by
  rw [tap_same g t on o hf h]; exact fun _ h => h

/-- every new event of setTap is the one tap event of a real change -/
theorem tap_new_events (g : Game) (t : Nat) (on : Bool) (e : Event) (he : e ∈ (setTap g t on).evs)
    (hn : e ∉ g.evs) : e = .tap t on ∧ ∃ o, findBf g t = some o ∧ o.p.tapped ≠ on := by
  rcases tap_event_iff g t on with h | ⟨o, hf, ht, h⟩
  · rw [h] at he; exact absurd he hn
  · rw [h] at he
    rcases List.mem_append.mp he with h1 | h1
    · exact absurd h1 hn
    · exact ⟨by simpa using h1, o, hf, ht⟩

/-- 603.2e: playing a land (entering tapped or not) emits only its zone event -/
theorem land_no_tap (g : Game) (o : GO) (t : Nat) (on : Bool) :
    ∀ e ∈ (toBf g o).evs, e ∉ g.evs → becomes t on e = false := by
  intro e he hn
  simp only [toBf, List.mem_append, List.mem_singleton] at he
  rcases he with h | h
  · exact absurd h hn
  · subst h; rfl

/-- moving a permanent between zones emits no tap event either -/
theorem moveBf_no_tap (g : Game) (x : Nat) (z : Zone) (t : Nat) (on : Bool) :
    ∀ e ∈ (moveBf g x z).evs, e ∉ g.evs → becomes t on e = false := by
  intro e he hn
  unfold moveBf at he; split at he
  · exact absurd he hn
  · simp only [List.mem_append, List.mem_singleton] at he
    rcases he with h | h
    · exact absurd h hn
    · subst h; rfl

end CR.BecomesEvent
