/-!
# 603.7 delayed triggered abilities (generic over event type ε)
* 7a created during resolution; can't trigger on events before it existed (only future events)
* 7b triggers only once (next time its event occurs) unless it has a duration ("this turn")
  — then every occurrence; simultaneous events with no duration: triggers once
* 7c object reference: if the object left its expected zone, the effect does nothing to it
* 7d-g source/controller fixed when created
-/
namespace CR.Del

structure D (ε : Type) where
  pat : ε → Bool
  ctl : Nat
  src : Nat
  lasting : Bool        -- has a stated duration (7b)

/-- feed a batch of simultaneous events: returns (fired copies, abilities still waiting) -/
def step {ε} (ds : List (D ε)) (evs : List ε) : List (D ε) × List (D ε) :=
  let hit := ds.filter fun d => evs.any d.pat
  let fired := ds.flatMap fun d => if evs.any d.pat then (if d.lasting then (evs.filter d.pat).map fun _ => d else [d]) else []
  (fired, ds.filter fun d => d.lasting || !evs.any d.pat)

/-- 7b: a one-shot delayed trigger fires once even for many simultaneous matching events, then is gone -/
theorem oneshot_once {ε} (d : D ε) (evs : List ε) (hl : d.lasting = false) (h : evs.any d.pat = true) :
    (step [d] evs).1 = [d] ∧ (step [d] evs).2 = [] := by
  have h2 := h; simp only [List.any_eq_true] at h2; simp [step, hl, h, h2]

/-- with a duration: one trigger per matching event, still waiting afterwards -/
theorem lasting_each {ε} (d : D ε) (evs : List ε) (hl : d.lasting = true) :
    (step [d] evs).1.length = (evs.filter d.pat).length ∧ (step [d] evs).2 = [d] := by
  constructor
  · simp only [step, List.flatMap_cons, List.flatMap_nil, List.append_nil, hl, ite_true]
    split
    · simp
    · rename_i hn; have : List.filter d.pat evs = [] := List.filter_eq_nil_iff.mpr (by intro x hx; simp_all); simp [this]
  · simp [step, hl]

/-- no matching event: nothing fires, nothing is removed -/
theorem no_match {ε} (ds : List (D ε)) (evs : List ε) (h : ∀ d ∈ ds, evs.any d.pat = false) :
    (step ds evs).1 = [] ∧ (step ds evs).2 = ds := by
  constructor
  · simp only [step, List.flatMap_eq_nil_iff]; intro d hd; simp [h d hd]
  · simp only [step]; apply List.filter_eq_self.mpr; intro d hd; simp [h d hd]

/-- 7d-g: copies keep the controller and source fixed at creation -/
theorem fired_ctl {ε} (ds : List (D ε)) (evs : List ε) (x : D ε) (hx : x ∈ (step ds evs).1) : x ∈ ds := by
  simp only [step, List.mem_flatMap] at hx
  obtain ⟨d, hd, hx⟩ := hx
  split at hx
  · split at hx
    · simp at hx; obtain ⟨_, _, rfl⟩ := hx; exact hd
    · simp at hx; subst hx; exact hd
  · simp at hx
end CR.Del
