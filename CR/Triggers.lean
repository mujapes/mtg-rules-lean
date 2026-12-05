import CR.Zones
import CR.Window
/-!
# CR 603 — Triggered abilities

* 603.2   a triggered ability triggers whenever its trigger event occurs
* 113.6   abilities of permanents function only on the battlefield (default)
* 603.6a  enters-the-battlefield abilities: checked against the game *after* the event
* 603.10  leaves-the-battlefield abilities "look back in time": checked against the game
          as it existed immediately *before* the event (603.10a)
* 603.3   once triggered, the ability waits; it is put on the stack at the next window
          (Window.lean) under its source's controller

A card's triggered abilities are data: patterns `source → event → Bool`. The rule
machinery below is card-independent.
-/

namespace CR

/-- a trigger condition, given the would-be source object and an event -/
abbrev Pat := Obj → Ev → Bool

/-- 603.10a: zone changes *from* the battlefield look back in time. -/
def Ev.looksBack : Ev → Bool
  | .moved _ _ frm _ => frm == .battlefield

/-- which game state an event's triggers are checked against -/
def lookIn (pre post : St) (e : Ev) : St := if e.looksBack then pre else post

/-- the triggered abilities (source id, ability index) that trigger on one event -/
def fires (abil : Nat → List Pat) (pre post : St) (e : Ev) : List (Waiting (Nat × Nat)) :=
  (lookIn pre post e).objs.flatMap fun o =>
    if o.zone == .battlefield then
      (List.range (abil o.card).length).filterMap fun k =>
        match (abil o.card)[k]? with
        | some p => if p o e then some ⟨o.ctrl, (o.id, k)⟩ else none
        | none => none
    else []

/-- 603.2: everything that triggered during the events of one action -/
def collect (abil : Nat → List Pat) (pre post : St) (evs : List Ev) : List (Waiting (Nat × Nat)) :=
  evs.flatMap (fires abil pre post)

/-! ## Theorems (all states, all cards) -/

/-- 603.10: a permanent that leaves the battlefield still triggers on its own leaving
(e.g. "when this dies") because the check looks back to before the event — even though
the object does not exist afterwards (400.7). -/
theorem lookback_fires (abil : Nat → List Pat) (pre post : St) (o : Obj) (new : Nat) (z : Zone)
    (k : Nat) (p : Pat) (ho : o ∈ pre.objs) (hz : o.zone = .battlefield)
    (hk : (abil o.card)[k]? = some p) (hp : p o (.moved o.id new .battlefield z) = true) :
    ⟨o.ctrl, (o.id, k)⟩ ∈ collect abil pre post [.moved o.id new .battlefield z] := by
  have hlt : k < (abil o.card).length := by
    rcases List.getElem?_eq_some_iff.mp hk with ⟨h, _⟩; exact h
  simp only [collect, List.flatMap_cons, List.flatMap_nil, List.append_nil, fires, lookIn,
    Ev.looksBack, beq_self_eq_true, if_true]
  refine List.mem_flatMap.mpr ⟨o, ho, ?_⟩
  simp only [hz, beq_self_eq_true, if_true]
  refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hlt, ?_⟩
  simp [hk, hp]

/-- 603.6a: for an event that does not look back, only objects present afterwards can
trigger — an object that existed only before the event cannot. -/
theorem forward_only (abil : Nat → List Pat) (pre post : St) (e : Ev) (hb : e.looksBack = false)
    (w : Waiting (Nat × Nat)) (hw : w ∈ fires abil pre post e) :
    ∃ o ∈ post.objs, o.id = w.ab.1 ∧ o.zone = .battlefield := by
  simp only [fires, lookIn, hb] at hw
  simp only [Bool.false_eq_true, if_false] at hw
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  by_cases hz : o.zone = .battlefield
  · simp only [hz, beq_self_eq_true, if_true] at hw
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
    split at hk
    · split at hk
      · cases hk; exact ⟨o, ho, rfl, hz⟩
      · cases hk
    · cases hk
  · have : (o.zone == Zone.battlefield) = false := by simpa using hz
    simp [this] at hw

/-- 113.6: only permanents' abilities trigger (the source was on the battlefield in the
state the event is checked against). -/
theorem source_on_battlefield (abil : Nat → List Pat) (pre post : St) (e : Ev)
    (w : Waiting (Nat × Nat)) (hw : w ∈ fires abil pre post e) :
    ∃ o ∈ (lookIn pre post e).objs, o.id = w.ab.1 ∧ o.zone = .battlefield ∧ o.ctrl = w.ctrl := by
  simp only [fires] at hw
  obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
  by_cases hz : o.zone = .battlefield
  · simp only [hz, beq_self_eq_true, if_true] at hw
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hw
    split at hk
    · split at hk
      · cases hk; exact ⟨o, ho, rfl, hz, rfl⟩
      · cases hk
    · cases hk
  · have : (o.zone == Zone.battlefield) = false := by simpa using hz
    simp [this] at hw

/-- Triggers from separate events of one action are all collected (603.2: each event
is checked; nothing is dropped by batching). -/
theorem collect_append (abil : Nat → List Pat) (pre post : St) (a b : List Ev) :
    collect abil pre post (a ++ b) = collect abil pre post a ++ collect abil pre post b := by
  simp [collect, List.flatMap_append]

end CR
