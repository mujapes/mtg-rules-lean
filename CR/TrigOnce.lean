import CR.GameTrig
/-!
# 603.2c/603.2g: an ability triggers once per occurrence of its event (R22)

The loop's trigger collection (`Gm.collect`, used by GameValidAll.trigC on the events of each move)
reads the event list one event at a time (`Gm.fires`).

* 603.2g  no event, nothing triggers (collect_nil); what triggers is decided by the events that
          actually happened (collect_cons / collect_append: exactly the union of the events' own
          triggers, nothing from outside the list)
* 603.2c  one event: each triggered ability of one object at most once (fires_eq, perObj_nodup); an event
          occurring k times triggers k times (collect_replicate, length_replicate)
-/
namespace CR.TrigOnce
open CR CR.Gm CR.SB

theorem collect_nil (abil) (pre post : Game) : collect abil pre post [] = [] := rfl

theorem collect_cons (abil) (pre post : Game) (e : Event) (es : List Event) :
    collect abil pre post (e :: es) = fires abil pre post e ++ collect abil pre post es := by
  simp [collect]

theorem collect_append (abil) (pre post : Game) (a b : List Event) :
    collect abil pre post (a ++ b) = collect abil pre post a ++ collect abil pre post b := by
  simp [collect]

/-- 603.2g: everything collected comes from one of the events -/
theorem collect_from (abil) (pre post : Game) (evs : List Event) (w : Waiting (Nat × Nat))
    (h : w ∈ collect abil pre post evs) : ∃ e ∈ evs, w ∈ fires abil pre post e := by
  simpa [collect] using h

/-- 603.2c: an event occurring k times triggers its abilities k times -/
theorem collect_replicate (abil) (pre post : Game) (e : Event) :
    ∀ k, collect abil pre post (List.replicate k e) = (List.replicate k (fires abil pre post e)).flatten
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, collect_cons, collect_replicate abil pre post e k]; rfl

theorem length_replicate (abil) (pre post : Game) (e : Event) (k : Nat) :
    (collect abil pre post (List.replicate k e)).length = k * (fires abil pre post e).length := by
  rw [collect_replicate]; induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem nodup_filterMap {β : Type} (f : Nat → Option β) (inj : ∀ a a' b, b ∈ f a → b ∈ f a' → a = a') :
    ∀ l : List Nat, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have ih := nodup_filterMap f inj l (List.nodup_cons.mp h).2
    rw [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨a', ha', hb⟩ := List.mem_filterMap.mp hm
      have := inj a a' b (by rw [hf]; rfl) (by rw [hb]; rfl)
      exact ha (this ▸ ha')

/-- the triggers of one object o on one event -/
def objFires (abil : GO → List GPat) (g : Game) (o : GO) (e : Event) : List (Waiting (Nat × Nat)) :=
  (List.range (abil o).length).filterMap fun k =>
    match (abil o)[k]? with
    | some p => if trigHas g o k && p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
    | none => none


/-- the loop's `fires` is objFires over the objects that saw the event, plus ward and cascade -/
theorem fires_eq (abil : GO → List GPat) (pre post : Game) (e : Event) :
    fires abil pre post e = ((lookIn pre post e).objs.flatMap fun o => if hasAbil (lookIn pre post e) o &&
      triggerEventInRange (lookIn pre post e) o e then objFires abil (lookIn pre post e) o e ++ grantFires (lookIn pre post e) o e else [])
      ++ (wardFires (lookIn pre post e) e ++ (cascFires (lookIn pre post e) e ++
        (tabFires (lookIn pre post e) e ++ graveyardEntryFires abil pre post e))) := rfl
theorem objFires_key (abil : GO → List GPat) (g : Game) (o : GO) (e : Event) (k : Nat) (w : Waiting (Nat × Nat))
    (h : w ∈ (match (abil o)[k]? with
      | some p => if trigHas g o k && p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
      | none => none : Option (Waiting (Nat × Nat)))) : w.ab = (o.p.id, 2 * k + 2) := by
  split at h
  · split at h
    · simp at h; rw [← h]
    · cases h
  · cases h

/-- 603.2c: on one event each triggered ability of one object triggers at most once -/
theorem perObj_nodup (abil : GO → List GPat) (g : Game) (o : GO) (e : Event) : (objFires abil g o e).Nodup := by
  unfold objFires
  apply nodup_filterMap _ _ _ List.nodup_range
  intro a a' w h h'
  have e1 := objFires_key abil g o e a w h
  have e2 := objFires_key abil g o e a' w h'
  rw [e1] at e2; simp at e2; omega

end CR.TrigOnce
