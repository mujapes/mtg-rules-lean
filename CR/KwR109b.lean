import CR.Keywords
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R109: "If [an object] has multiple instances of [triggered keyword], each triggers separately"
on the loop's trigger collection (GameTrig.fires, read by collect at every event)

`fires` gives every ability index of an object a waiting trigger of its own, keyed (object id, 2k+2).
A card whose keyword list holds n instances of a triggered keyword (allPats: printed then kwPats)
therefore puts n separate, pairwise distinct triggers on the waiting list when the event matches.
-/
namespace CR.KwR109b
open CR CR.Gm

/-- every matching ability index of an object with abilities gives its own waiting trigger -/
theorem fires_index (abil : GO → List GPat) (pre post : Game) (e : Event) (o : GO)
    (ho : o ∈ (lookIn pre post e).objs) (ha : hasAbil (lookIn pre post e) o = true)
    (k : Nat) (p : GPat) (hk : (abil o)[k]? = some p) (hp : p o e = true) (hth : trigHas (lookIn pre post e) o k = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  unfold fires sourceFires
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨o, ho, ?_⟩
  simp only [ha, within, Bool.and_self, if_true]
  apply List.mem_append_left; apply List.mem_filterMap.mpr
  refine ⟨k, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1, ?_⟩
  simp [hk, hp, hth]

theorem kwPats_rep_get (p : GPat) : ∀ (n j : Nat), j < n → (kwPats (List.replicate n (.trig p)))[j]? = some p
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by simp [List.replicate_succ, kwPats]
  | n + 1, j + 1, h => by
    simp only [List.replicate_succ, kwPats, List.getElem?_cons_succ]
    exact kwPats_rep_get p n j (by omega)

/-- THEOREM (each instance triggers separately): an object whose triggered abilities are its printed
ones followed by n instances of the keyword pattern p (card data: allPats) gets, on an event p
matches, n waiting triggers, one per instance, at distinct indices -/
theorem each_triggers (printed : Nat → List GPat) (kws : Nat → List Kw) (abil : GO → List GPat)
    (pre post : Game) (e : Event) (o : GO) (ho : o ∈ (lookIn pre post e).objs)
    (ha : hasAbil (lookIn pre post e) o = true) (habil : abil o = allPats printed kws o.p.name)
    (p : GPat) (n : Nat) (hn : kws o.p.name = List.replicate n (.trig p)) (hp : p o e = true)
    (j : Nat) (hj : j < n) (hth : trigHas (lookIn pre post e) o ((printed o.p.name).length + j) = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, 2 * ((printed o.p.name).length + j) + 2)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  apply fires_index abil pre post e o ho ha _ p _ hp hth within
  rw [habil, allPats, hn, List.getElem?_append_right (by omega)]
  simpa using kwPats_rep_get p n j hj

/-- the n triggers are pairwise different waiting entries -/
theorem each_distinct (pl i a j1 j2 : Nat) (h : j1 ≠ j2) :
    (⟨pl, (i, 2 * (a + j1) + 2)⟩ : Waiting (Nat × Nat)) ≠ ⟨pl, (i, 2 * (a + j2) + 2)⟩ := by
  intro e; simp at e; omega
end CR.KwR109b
