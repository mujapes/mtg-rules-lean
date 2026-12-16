import CR.GameTrig
/-!
# W3: the triggered-keyword table and the game-inherent trigger table on the real collector

The W3 hub pass gave the game two tables read by the trigger collector `Gm.fires` (GameTrig):
* `Game.kwT : List KT`: a row (keyword flag, zone it functions in, trigger condition) makes every
  object in that zone trigger once per instance (flag, parameter) of that keyword in its LIVE
  parameterised keyword list (`kwP6`, layer 6: printed, copied, granted, lost), with stack key
  (object id, kwKey row parameter controller subject) (`ktFires`);
* `Game.gT`: rows with no source (monarch, initiative, rad counters, ...): on an event, the
  (controller, subject) pairs they trigger for (`gtFires`).
This module proves, for every game and event, what the two collectors produce (general schemas
the keyword rules are instances of): a matching instance triggers (`kt_fires_mem`), nothing else
does (`kt_fires_iff`), every instance triggers separately (`kt_chunk_sub`, `kt_each`), face-down
objects and objects outside the row's zone do not trigger, the controller is the permanent's or
spell's controller and otherwise the owner (`trigCtl`), the triggers reach the collector `fires`
(`kt_in_fires`, `gt_in_fires`) and the stack key decodes back to row, parameter, controller and
subject (`kwKey_dec`, `gtKey_dec`). No card names.
-/
namespace CR.KwTrigGen
open CR CR.Gm

/-- the triggers one object o gives for row j (t = g.kwT[j]) on event e: one per instance -/
def chunk (g : Game) (e : Event) (o : GO) (j : Nat) (t : KT) : List (Waiting (Nat × Nat)) :=
  ktChunk g e o j t

theorem sub_flatMap {α β : Type} (f : α → List β) : ∀ (l : List α) (a : α), a ∈ l → List.Sublist (f a) (l.flatMap f)
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: l, a, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sub_flatMap f l a h).trans (List.sublist_append_right _ _)

/-- THEOREM (702.1, 603.2, "each instance triggers separately"): for an object face up (708.2a) in
the zone of row j, all of its triggers for that row (one per matching keyword instance, chunk) are
among the triggers the table collector produces for the event -/
theorem kt_chunk_sub (g : Game) (e : Event) (o : GO) (ho : o ∈ g.objs) (hd : downNow g o.p.id = false) (visible : triggerFacePublic g o = true)
    (j : Nat) (t : KT) (ht : g.kwT[j]? = some t) (hz : o.zone = t.zone) :
    List.Sublist (chunk g e o j t) (ktFires g e) := by
  have hj : j < g.kwT.length := (List.getElem?_eq_some_iff.mp ht).1
  unfold ktFires
  refine List.Sublist.trans ?_ (sub_flatMap _ g.objs o ho)
  simp only [hd, visible, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
  refine List.Sublist.trans ?_ (sub_flatMap _ (List.range g.kwT.length) j (List.mem_range.mpr hj))
  simp only [ht, hz, beq_self_eq_true, ite_true]
  exact List.Sublist.refl _

/-- THEOREM (702.1, 603.2): a keyword instance (flag of row j, parameter p) on an object face up in
the row's zone whose trigger condition matches the event triggers, controlled by trigCtl o, with the
row, parameter, controller and subject in its stack key -/
theorem kt_instance_fires_for_event (g : Game) (e ev : Event) (o : GO)
    (ho : o ∈ g.objs) (hd : downNow g o.p.id = false) (visible : triggerFacePublic g o = true)
    (j : Nat) (t : KT) (ht : g.kwT[j]? = some t) (hz : o.zone = t.zone)
    (p : Nat) (hp : (t.flag, p) ∈ ktInstances g o t) (x : Nat)
    (he : ev ∈ ktEvents g t e) (within : triggerEventInRange g o ev = true) (hx : t.pat g.view o p ev = some x) :
    (⟨trigCtl o, (o.p.id, kwKey j p (trigCtl o) x)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e := by
  refine (kt_chunk_sub g e o ho hd visible j t ht hz).subset ?_
  unfold chunk ktChunk
  refine List.mem_flatMap.mpr ⟨(t.flag, p), List.mem_filter.mpr ⟨hp, by simp⟩, ?_⟩
  exact List.mem_filterMap.mpr ⟨ev, List.mem_filter.mpr ⟨he, within⟩, by simp [hx]⟩

/-- A keyword instance participates in collection even for a row that
also recognizes an intrinsic ability. -/
theorem kt_fires_for_event (g : Game) (e ev : Event) (o : GO)
    (ho : o ∈ g.objs) (hd : downNow g o.p.id = false) (visible : triggerFacePublic g o = true)
    (j : Nat) (t : KT) (ht : g.kwT[j]? = some t) (hz : o.zone = t.zone)
    (p : Nat) (hp : (t.flag, p) ∈ kwP6 g o) (x : Nat)
    (he : ev ∈ ktEvents g t e) (within : triggerEventInRange g o ev = true) (hx : t.pat g.view o p ev = some x) :
    (⟨trigCtl o, (o.p.id, kwKey j p (trigCtl o) x)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e :=
  kt_instance_fires_for_event g e ev o ho hd visible j t ht hz p (ktInstances_contains g o t _ hp)
    x he within hx

theorem kt_fires_mem (g : Game) (e : Event) (o : GO) (ho : o ∈ g.objs) (hd : downNow g o.p.id = false) (visible : triggerFacePublic g o = true)
    (j : Nat) (t : KT) (ht : g.kwT[j]? = some t) (hz : o.zone = t.zone) (p : Nat) (hp : (t.flag, p) ∈ kwP6 g o)
    (x : Nat) (hx : t.pat g.view o p e = some x) (within : triggerEventInRange g o e = true) :
    (⟨trigCtl o, (o.p.id, kwKey j p (trigCtl o) x)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e :=
  kt_fires_for_event g e e o ho hd visible j t ht hz p hp x (ktEvents_self g t e) within hx

/-- THEOREM (702.1, 603.2, 708.2a, 113.6k): EXACTLY these trigger: every trigger of the table
collector comes from a live keyword or intrinsic instance of a row on a face-up object in the row's zone whose
condition matched the event -/
theorem kt_fires_iff (g : Game) (e : Event) (w : Waiting (Nat × Nat)) :
    w ∈ ktFires g e ↔ ∃ o ∈ g.objs, downNow g o.p.id = false ∧ triggerFacePublic g o = true ∧ ∃ j t, g.kwT[j]? = some t ∧ o.zone = t.zone ∧
      ∃ p, (t.flag, p) ∈ ktInstances g o t ∧ ∃ ev ∈ ktEvents g t e, triggerEventInRange g o ev = true ∧ ∃ x,
        t.pat g.view o p ev = some x ∧ w = ⟨trigCtl o, (o.p.id, kwKey j p (trigCtl o) x)⟩ := by
  constructor
  · intro hw
    unfold ktFires at hw
    obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
    cases hd : downNow g o.p.id
    · have visible : triggerFacePublic g o = true := by
        by_cases known : triggerFacePublic g o = true
        · exact known
        · have absent : triggerFacePublic g o = false := Bool.eq_false_iff.mpr known
          simp [hd, absent] at hw
      simp only [hd, visible, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false] at hw
      obtain ⟨j, _, hw⟩ := List.mem_flatMap.mp hw
      cases ht : g.kwT[j]? with
      | none => simp [ht] at hw
      | some t =>
        simp only [ht] at hw
        by_cases hz : o.zone = t.zone
        · simp only [hz, beq_self_eq_true, if_true] at hw
          unfold ktChunk at hw
          obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hw
          obtain ⟨ev, he, hw⟩ := List.mem_filterMap.mp hw
          obtain ⟨he, within⟩ := List.mem_filter.mp he
          obtain ⟨hv, hf⟩ := List.mem_filter.mp hv
          have hf : v.1 = t.flag := by simpa using hf
          cases hx : t.pat g.view o v.2 ev with
          | none => simp [hx] at hw
          | some x =>
            simp only [hx, Option.map_some, Option.some.injEq] at hw
            exact ⟨o, ho, hd, visible, j, t, ht, hz, v.2, by rw [← hf]; exact hv, ev, he, within, x, hx, hw.symm⟩
        · have : (o.zone == t.zone) = false := by simpa using hz
          simp [this] at hw
    · simp [hd] at hw
  · rintro ⟨o, ho, hd, visible, j, t, ht, hz, p, hp, ev, he, within, x, hx, rfl⟩
    exact kt_instance_fires_for_event g e ev o ho hd visible j t ht hz p hp x he within hx

/-- A registered keyword trigger only observes a source whose face is
visible to all players. -/
theorem kt_public_source (g : Game) (e : Event) (w : Waiting (Nat × Nat)) (hw : w ∈ ktFires g e) :
    ∃ o ∈ g.objs, triggerFacePublic g o = true ∧ w.ab.1 = o.p.id := by
  obtain ⟨o, ho, _, visible, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := (kt_fires_iff g e w).mp hw
  exact ⟨o, ho, visible, rfl⟩

/-- THEOREM (708.2a): a face-down object's keywords trigger nothing -/
theorem kt_down (g : Game) (e : Event) (w : Waiting (Nat × Nat)) (hw : w ∈ ktFires g e) :
    ∃ o ∈ g.objs, downNow g o.p.id = false ∧ w.ab.1 = o.p.id := by
  obtain ⟨o, ho, hd, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := (kt_fires_iff g e w).mp hw
  exact ⟨o, ho, hd, rfl⟩

/-- THEOREM (702.1 "each instance triggers separately"): when the row's condition matches the event
for every parameter, the object gives exactly one trigger per instance of the keyword it has -/
theorem kt_each (g : Game) (e : Event) (o : GO) (j : Nat) (t : KT)
    (hs : ktEvents g t e = [e]) (within : triggerEventInRange g o e = true) (hall : ∀ p, (t.pat g.view o p e).isSome = true) :
    (chunk g e o j t).length = ((ktInstances g o t).filter (fun v => v.1 == t.flag)).length := by
  unfold chunk ktChunk
  rw [hs]
  simp only [List.filter_cons, within, List.filter_nil, if_true]
  generalize (ktInstances g o t).filter (fun v => v.1 == t.flag) = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.flatMap_cons]
    have := hall v.2
    cases hx : t.pat g.view o v.2 e with
    | none => rw [hx] at this; cases this
    | some x => simp [hx, ih, Nat.add_comm]

/-- THEOREM (603.3a, 113.6k): the controller of a triggered keyword is its object's controller on the
battlefield or the stack, and its owner in any other zone -/
theorem trigCtl_bf (o : GO) (h : o.zone = .battlefield) : trigCtl o = o.p.ctrl := by simp [trigCtl, h]
theorem trigCtl_other (o : GO) (h1 : o.zone ≠ .battlefield) (h2 : o.zone ≠ .stack) : trigCtl o = o.owner := by
  have a : (o.zone == .battlefield) = false := by simpa using h1
  have b : (o.zone == .stack) = false := by simpa using h2
  simp [trigCtl, a, b]

/-- the table collectors' output reaches the collector of the loop -/
theorem kt_in_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ ktFires (lookIn pre post e) e) : w ∈ fires abil pre post e :=
  table_in_fires abil pre post e w (List.mem_append_left _ hw)

theorem gt_in_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (w : Waiting (Nat × Nat))
    (hw : w ∈ gtFires (lookIn pre post e) e) : w ∈ fires abil pre post e :=
  table_in_fires abil pre post e w (List.mem_append_right _ hw)

/-- Register a printed trigger that functions from a specified zone in
the existing zone-aware trigger table. Its subject is its source object. -/
def printedZoneTrigger (flag : Nat) (zone : Zone) (pattern : GPat) : KT :=
  { flag := flag, zone := zone, pat := fun _ source _ event =>
      if pattern source event then some source.p.id else none }

theorem printedZoneTrigger_fires (g : Game) (e : Event) (o : GO) (j flag parameter : Nat)
    (zone : Zone) (pattern : GPat) (ho : o ∈ g.objs) (hd : downNow g o.p.id = false)
    (visible : triggerFacePublic g o = true)
    (ht : g.kwT[j]? = some (printedZoneTrigger flag zone pattern))
    (hz : o.zone = zone) (hp : (flag, parameter) ∈ kwP6 g o)
    (hm : pattern o e = true) (within : triggerEventInRange g o e = true) :
    (⟨trigCtl o, (o.p.id, kwKey j parameter (trigCtl o) o.p.id)⟩ : Waiting (Nat × Nat)) ∈ ktFires g e := by
  apply kt_fires_for_event g e e o ho hd visible j _ ht hz parameter hp o.p.id
  · cases e <;> simp [ktEvents, printedZoneTrigger]
  · exact within
  · simp [printedZoneTrigger, hm]

/-- THEOREM (726.2/727.2/729.1 schema): a game-inherent row j that triggers for (c, x) on the event
gives one trigger controlled by c with stack key (x, gtKey j c x); and nothing else comes from the
inherent table -/
theorem gt_fires_iff (g : Game) (e : Event) (w : Waiting (Nat × Nat)) :
    w ∈ gtFires g e ↔ ∃ j t, g.gT[j]? = some t ∧ ∃ cx ∈ t g.view e, w = ⟨cx.1, (cx.2, gtKey j cx.1 cx.2)⟩ := by
  unfold gtFires
  constructor
  · intro hw
    obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
    cases ht : g.gT[j]? with
    | none => simp [ht] at hw
    | some t =>
      simp only [ht] at hw
      obtain ⟨cx, hcx, rfl⟩ := List.mem_map.mp hw
      exact ⟨j, t, ht, cx, hcx, rfl⟩
  · rintro ⟨j, t, ht, cx, hcx, rfl⟩
    have hj : j < g.gT.length := (List.getElem?_eq_some_iff.mp ht).1
    refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    simp only [ht]
    exact List.mem_map.mpr ⟨cx, hcx, rfl⟩

theorem ktBase_eq : ktBase = 2051 := rfl

/-- THEOREM: the stack key of a triggered keyword decodes to its row, parameter, controller and
subject, is a table key (isKT) and not an inherent one -/
theorem kwKey_dec (s j p c x : Nat) (hj : j < 64) (hp : p < 1024) (hc : c < 64) :
    isKT (s, kwKey j p c x) = true ∧ isGT (s, kwKey j p c x) = false ∧ ktJ (s, kwKey j p c x) = j ∧
    ktC (s, kwKey j p c x) = c ∧ ktP (s, kwKey j p c x) = p ∧ ktX (s, kwKey j p c x) = x := by
  have e1 : kwKey j p c x - ktBase = 4 * (j + 64 * (c + 64 * (p + 1024 * x))) := by simp only [kwKey]; omega
  have hg : isGT (s, kwKey j p c x) = false := by
    simp only [isGT, e1, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; right; omega
  refine ⟨?_, hg, ?_, ?_, ?_, ?_⟩
  · have h1 : kwKey j p c x % 2 = 1 := by simp only [kwKey, ktBase_eq]; omega
    have h2 : ktBase ≤ kwKey j p c x := by simp only [kwKey]; omega
    simp [isKT, h1, h2]
  · simp only [ktJ, e1]; omega
  · simp only [ktC, e1]; omega
  · simp only [ktP, e1]; omega
  · simp only [ktX, hg, e1, Bool.false_eq_true, ite_false]; omega

theorem gtKey_dec (s j c x : Nat) (hj : j < 64) (hc : c < 64) :
    isKT (s, gtKey j c x) = true ∧ isGT (s, gtKey j c x) = true ∧ ktJ (s, gtKey j c x) = j ∧
    ktC (s, gtKey j c x) = c ∧ ktX (s, gtKey j c x) = x := by
  have e1 : gtKey j c x - ktBase = 2 + 4 * (j + 64 * (c + 64 * x)) := by simp only [gtKey]; omega
  have hk : isKT (s, gtKey j c x) = true := by
    have h1 : gtKey j c x % 2 = 1 := by simp only [gtKey, ktBase_eq]; omega
    have h2 : ktBase ≤ gtKey j c x := by simp only [gtKey]; omega
    simp [isKT, h1, h2]
  have hg : isGT (s, gtKey j c x) = true := by
    simp only [isGT, hk, e1, Bool.true_and, beq_iff_eq] <;> omega
  refine ⟨hk, hg, ?_, ?_, ?_⟩
  · simp only [ktJ, e1]; omega
  · simp only [ktC, e1]; omega
  · simp only [ktX, hg, e1, ite_true]; omega

/-- a table key is never a spell (0), a printed trigger (2k+2), a ward key or the cascade key -/
theorem kt_not_other (k : Nat × Nat) (h : isKT k = true) :
    k.2 ≠ 0 ∧ (∀ i, k.2 ≠ 2 * i + 2) ∧ isWard k = false ∧ isCasc k = false := by
  unfold isKT at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ktBase ≤ k.2 := of_decide_eq_true h2
  rw [ktBase_eq] at h3
  refine ⟨by omega, fun i => by omega, ?_, ?_⟩
  · simp [isWard, show k.2 % 4 ≠ 2 by omega]
  · simp only [isCasc, cascKey, wardN, beq_eq_false_iff_ne, ne_eq]; omega

end CR.KwTrigGen
