import CR.GameTap
/-!
# 702.26 phasing — status, not a zone change

* 702.26b a phased-out permanent is treated as though it doesn't exist: every rule reads
          `view g` (the game without phased-out objects)
* 702.26d phasing never changes zones or control: `objs` unchanged, no zone events
* 702.26g Auras/Equipment attached phase out with it (indirectly); 702.26h direct+indirect =
          indirect; only directly phased-out ones phase in on their own (indirect ones come back
          with their host)
* 702.26a untap step: phased-in permanents with phasing the active player controls phase out,
          simultaneously phased-out ones that phased out directly phase in
-/
namespace CR.Gm
open CR

def isOut (g : Game) (i : Nat) : Bool := g.out.any (·.1 == i)

/-- 702.26b: the game as the rules see it -/
def view (g : Game) : Game := { g with objs := g.objs.filter fun o => !isOut g o.p.id }

/-- objects attached (directly) to `i` on the battlefield -/
def attachedTo (g : Game) (i : Nat) : List Nat :=
  (g.objs.filter fun o => onBf o && o.p.attached == some i).map (·.p.id)

/-- phase out a set of permanents directly, their attachments indirectly (702.26g/h) -/
def phaseOut (g : Game) (ids : List Nat) : Game :=
  let ind := ids.flatMap (attachedTo g)
  let direct := ids.filter fun i => !ind.contains i
  { g with out := g.out ++ direct.map (·, true) ++ ind.map (·, false) }

/-- phase in the directly phased-out permanents in `ids` and everything indirectly out with them -/
def phaseIn (g : Game) (ids : List Nat) : Game :=
  let back := ids ++ ids.flatMap (attachedTo g)
  { g with out := g.out.filter fun e => !back.contains e.1 }

/-! ## Theorems (all states) -/

/-- 702.26d: phasing changes no object, zone or player: only the status list -/
theorem phaseOut_objs (g : Game) (ids) : (phaseOut g ids).objs = g.objs ∧ (phaseOut g ids).evs = g.evs ∧
    (phaseOut g ids).pls = g.pls := ⟨rfl, rfl, rfl⟩
theorem phaseIn_objs (g : Game) (ids) : (phaseIn g ids).objs = g.objs ∧ (phaseIn g ids).evs = g.evs := ⟨rfl, rfl⟩

theorem isOut_of_mem (g : Game) (i : Nat) (b : Bool) (h : (i, b) ∈ g.out) : isOut g i = true :=
  List.any_eq_true.mpr ⟨_, h, by simp⟩

theorem view_hides (g : Game) (i : Nat) (h : isOut g i = true) : ∀ o ∈ (view g).objs, o.p.id ≠ i := by
  intro o ho heq; simp only [view, List.mem_filter] at ho; rw [heq, h] at ho; simp at ho

/-- 702.26b: a phased-out permanent is absent from what the rules see -/
theorem out_hidden (g : Game) (ids : List Nat) (i : Nat) (h : i ∈ ids) :
    ∀ o ∈ (view (phaseOut g ids)).objs, o.p.id ≠ i := by
  apply view_hides
  by_cases hi : i ∈ ids.flatMap (attachedTo g)
  · exact isOut_of_mem _ i false (by simp only [phaseOut, List.mem_append, List.mem_map]; exact Or.inr ⟨i, hi, rfl⟩)
  · exact isOut_of_mem _ i true (by
      simp only [phaseOut, List.mem_append, List.mem_map, List.mem_filter]
      exact Or.inl (Or.inr ⟨i, ⟨h, by simpa [List.contains_iff_mem] using hi⟩, rfl⟩))

/-- 702.26g: an Aura/Equipment attached to a phasing permanent is hidden too -/
theorem attached_hidden (g : Game) (ids : List Nat) (i a : Nat) (h : i ∈ ids) (ha : a ∈ attachedTo g i) :
    ∀ o ∈ (view (phaseOut g ids)).objs, o.p.id ≠ a :=
  view_hides _ a (isOut_of_mem _ a false (by
    simp only [phaseOut, List.mem_append, List.mem_map]
    exact Or.inr ⟨a, List.mem_flatMap.mpr ⟨i, h, ha⟩, rfl⟩))

/-- 702.26c: phasing back in what phased out (nothing else out before) leaves nothing out -/
theorem phase_round_trip (g : Game) (ids : List Nat) (h0 : g.out = []) :
    (phaseIn (phaseOut g ids) ids).out = [] := by
  simp only [phaseIn, phaseOut, h0, List.nil_append, List.filter_eq_nil_iff, List.mem_append, List.mem_map,
    List.mem_filter]
  intro e he
  rcases he with ⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, hx, rfl⟩
  · simp [List.contains_iff_mem, hx]
  · have hm : x ∈ ids ++ ids.flatMap (attachedTo (phaseOut g ids)) := List.mem_append_right _ hx
    have hc := List.contains_iff_mem.mpr hm
    simp only [phaseOut, h0, List.nil_append] at hc
    rw [hc]; simp

/-! ## Every rule runs on the view (702.26b), phased-out objects ride along untouched -/

def hidden (g : Game) : List GO := g.objs.filter fun o => isOut g o.p.id

/-- run any rule step `f` on what the rules see, then put the phased-out objects back -/
def withView (f : Game → Game) (g : Game) : Game :=
  let r := f (view g); { r with objs := r.objs ++ hidden g }

/-- 702.26b for ALL rules at once: a phased-out object is neither affected nor removed -/
theorem hidden_untouched (f : Game → Game) (g : Game) (o : GO) (ho : o ∈ g.objs) (hout : isOut g o.p.id = true) :
    o ∈ (withView f g).objs := by
  simp only [withView, hidden, List.mem_append, List.mem_filter]; exact Or.inr ⟨ho, hout⟩

/-- with nothing phased out, withView is the rule itself (objects as the rule leaves them) -/
theorem withView_none (f : Game → Game) (g : Game) (h : g.out = []) : (withView f g).objs = (f g).objs := by
  have hv : view g = g := by
    cases g; simp only [view, isOut] at *; subst h; simp
  have hh : hidden g = [] := by simp [hidden, isOut, h]
  simp [withView, hv, hh]

/-! ## 702.26a the phasing event of the untap step (simultaneous) -/

/-- permanents the active player controls, phased in, with phasing: they phase out -/
def goingOut (hasPh : GO → Bool) (g : Game) (pl : Nat) : List Nat :=
  (g.objs.filter fun o => onBf o && o.p.ctrl == pl && hasPh o && !isOut g o.p.id).map (·.p.id)

/-- permanents of the active player that phased out DIRECTLY: they phase in (702.26h) -/
def comingIn (g : Game) (pl : Nat) : List Nat :=
  (g.objs.filter fun o => onBf o && o.p.ctrl == pl && g.out.contains (o.p.id, true)).map (·.p.id)

/-- both lists come from the state BEFORE the event (simultaneous); 702.26m: skipped untap = no event -/
def phaseEvent (hasPh : GO → Bool) (skip : Bool) (g : Game) (pl : Nat) : Game :=
  if skip then g else phaseOut (phaseIn g (comingIn g pl)) (goingOut hasPh g pl)

theorem phaseEvent_skip (hasPh) (g : Game) (pl) : phaseEvent hasPh true g pl = g := by simp [phaseEvent]

/-- simultaneity: nothing phases both in and out in one event (a phased-in permanent with phasing
does not immediately flicker back out) -/
theorem in_out_disjoint (hasPh) (g : Game) (pl i : Nat) (hi : i ∈ comingIn g pl) : i ∉ goingOut hasPh g pl := by
  intro ho
  simp only [comingIn, goingOut, List.mem_map, List.mem_filter] at hi ho
  obtain ⟨o, ⟨_, h1⟩, rfl⟩ := hi
  obtain ⟨o', ⟨_, h2⟩, he⟩ := ho
  have : isOut g o.p.id = true := List.any_eq_true.mpr ⟨(o.p.id, true), by
    simp only [Bool.and_eq_true] at h1; exact List.contains_iff_mem.mp h1.2, by simp⟩
  rw [← he] at this; simp_all

/-- 702.26d: the phasing event moves no object and emits no event -/
theorem phaseEvent_objs (hasPh skip) (g : Game) (pl) :
    (phaseEvent hasPh skip g pl).objs = g.objs ∧ (phaseEvent hasPh skip g pl).evs = g.evs := by
  unfold phaseEvent; split <;> exact ⟨rfl, rfl⟩

end CR.Gm
