import CR.GameTap
import CR.GamePass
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

/-- 702.26b/d (R32, GAPS 318): the phased-out status is the zone value `.phased`. It is not a zone
change in the rules' sense (702.26d): same object and id, no zone event, owner, controller, counters,
damage, tapped state and attachment all kept. Every reader of the loop that looks at the battlefield
(onBf, zone = .battlefield) therefore treats a phased-out permanent as though it does not exist. -/
def phz (ids : List Nat) (z : Zone) (o : GO) : GO :=
  if ids.contains o.p.id && (o.zone == .battlefield || o.zone == .phased) then { o with zone := z } else o

/-- objects phased out attached to `i` (they come back with it, 702.26g) -/
def attachedOut (g : Game) (i : Nat) : List Nat :=
  (g.objs.filter fun o => o.zone == .phased && o.p.attached == some i).map (·.p.id)

/-- Remember the controller at the moment a permanent phased out
directly. Later control changes do not change its phase-in schedule. -/
@[simp] def phaseControllerTag : Nat := 188

def phaseReturnSeat (g : Game) (o : GO) : Nat :=
  ((g.ext phaseControllerTag).findSome? fun
    | [id, seat] => if id == (o.p.id : Int) then some seat.toNat else none
    | _ => none).getD o.p.ctrl

private def phaseOutControllers (g : Game) (direct : List Nat) : List (List Int) :=
  direct.filterMap fun id => (objById g id).map fun o => [(id : Int), (o.p.ctrl : Int)]

/-- phase out a set of permanents directly, their attachments indirectly (702.26g/h) -/
def phaseOut (g : Game) (ids : List Nat) : Game :=
  let ind := ids.flatMap (attachedTo g)
  let direct := ids.filter fun i => !ind.contains i
  { g with
    out := g.out ++ direct.map (·, true) ++ ind.map (·, false)
    objs := g.objs.map (phz (ids ++ ind) .phased)
    lki := g.lki ++ ((g.objs.filter fun o => onBf o && (ids ++ ind).contains o.p.id).map (lastKnownPerm g))
    ext := fun tag => if tag = phaseControllerTag then
      phaseOutControllers g direct ++ g.ext tag else g.ext tag }

theorem phaseOut_records_last_abilities (g : Game) (ids : List Nat) (source : GO)
    (present : source ∈ g.objs) (battlefield : onBf source = true)
    (chosen : (ids ++ ids.flatMap (attachedTo g)).contains source.p.id = true) :
    lastKnownPerm g source ∈ (phaseOut g ids).lki := by
  apply List.mem_append_right
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨present, by rw [battlefield, chosen]; rfl⟩

/-- phase in the directly phased-out permanents in `ids` and everything indirectly out with them -/
def phaseIn (g : Game) (ids : List Nat) : Game :=
  let back := ids ++ ids.flatMap (attachedOut g)
  { g with
    out := g.out.filter (fun e => !back.contains e.1)
    objs := g.objs.map (phz back .battlefield)
    ext := fun tag => if tag = phaseControllerTag then
      (g.ext tag).filter (fun row => !(row.head?.any (fun id => back.contains id.toNat)))
      else g.ext tag }

/-! ## Theorems (all states) -/

@[simp] theorem phz_id (ids z o) : (phz ids z o).p.id = o.p.id := by unfold phz; split <;> rfl
@[simp] theorem phz_p (ids z o) : (phz ids z o).p = o.p := by unfold phz; split <;> rfl
@[simp] theorem phz_token (ids z o) : (phz ids z o).token = o.token := by unfold phz; split <;> rfl
@[simp] theorem phz_owner (ids z o) : (phz ids z o).owner = o.owner := by unfold phz; split <;> rfl

/-- objects outside the battlefield (and not phased out) never change zone by phasing -/
theorem phz_other (ids z o) (h1 : o.zone ≠ .battlefield) (h2 : o.zone ≠ .phased) : (phz ids z o).zone = o.zone := by
  unfold phz; rw [if_neg (by simp [h1, h2])]

/-- phasing moves a permanent only between the battlefield and the phased-out status -/
theorem phz_bf (ids o) (z : Zone) (hz : z = .battlefield ∨ z = .phased) (h : o.zone = .battlefield ∨ o.zone = .phased) :
    (phz ids z o).zone = .battlefield ∨ (phz ids z o).zone = .phased := by
  unfold phz; split
  · exact hz
  · exact h

/-- 702.26d: phasing changes no object identity, owner, characteristics or event: only the status -/
theorem phaseOut_objs (g : Game) (ids) : (phaseOut g ids).objs.map (·.p) = g.objs.map (·.p) ∧ (phaseOut g ids).evs = g.evs ∧
    (phaseOut g ids).pls = g.pls := ⟨by simp [phaseOut, Function.comp_def], rfl, rfl⟩
theorem phaseIn_objs (g : Game) (ids) : (phaseIn g ids).objs.map (·.p) = g.objs.map (·.p) ∧ (phaseIn g ids).evs = g.evs :=
  ⟨by simp [phaseIn, Function.comp_def], rfl⟩

/-- 702.26b: a battlefield permanent that phases out is no longer on the battlefield (it does not exist for any reader) -/
theorem phaseOut_off (g : Game) (ids : List Nat) (o : GO) (ho : o ∈ g.objs) (hi : o.p.id ∈ ids) (hb : onBf o = true) :
    phz (ids ++ ids.flatMap (attachedTo g)) .phased o ∈ (phaseOut g ids).objs ∧ onBf (phz (ids ++ ids.flatMap (attachedTo g)) .phased o) = false := by
  refine ⟨List.mem_map_of_mem ho, ?_⟩
  have : (ids ++ ids.flatMap (attachedTo g)).contains o.p.id = true := List.contains_iff_mem.mpr (List.mem_append_left _ hi)
  simp only [onBf, beq_iff_eq] at hb
  unfold phz; rw [if_pos (by rw [this]; simp [hb])]; rfl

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

theorem attached_phased (g : Game) (ids : List Nat) (i x : Nat) (hi : i ∈ ids) (hx : x ∈ attachedTo g i) :
    x ∈ attachedOut (phaseOut g ids) i := by
  have hx0 := hx
  simp only [attachedTo, List.mem_map, List.mem_filter] at hx
  obtain ⟨o, ⟨ho, hc⟩, rfl⟩ := hx
  simp only [Bool.and_eq_true, onBf, beq_iff_eq] at hc
  have hin : (ids ++ ids.flatMap (attachedTo g)).contains o.p.id = true :=
    List.contains_iff_mem.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hx0⟩))
  simp only [attachedOut, phaseOut, List.mem_map, List.mem_filter]
  refine ⟨phz _ .phased o, ⟨⟨o, ho, rfl⟩, ?_⟩, by simp⟩
  unfold phz; rw [if_pos (by rw [hin]; simp [hc.1])]; simp [hc.2]

/-- 702.26c: phasing back in what phased out (nothing else out before) leaves nothing out -/
theorem phase_round_trip (g : Game) (ids : List Nat) (h0 : g.out = []) :
    (phaseIn (phaseOut g ids) ids).out = [] := by
  simp only [phaseIn, phaseOut, h0, List.nil_append, List.filter_eq_nil_iff, List.mem_append, List.mem_map,
    List.mem_filter]
  intro e he
  rcases he with ⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, hx, rfl⟩
  · simp [List.contains_iff_mem, hx]
  · have hm : x ∈ ids ++ ids.flatMap (attachedOut (phaseOut g ids)) := List.mem_append_right _ (by
      obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp hx; exact List.mem_flatMap.mpr ⟨i, hi, attached_phased g ids i x hi ha⟩)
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

/-- permanents the active player or team controls, phased in, with phasing: they phase out -/
def goingOut (hasPh : GO → Bool) (g : Game) (pl : Nat) : List Nat :=
  (g.objs.filter fun o => onBf o && seatAllowed g pl o.p.ctrl && hasPh o && !isOut g o.p.id).map (·.p.id)

/-- Phasing-until records are either legacy [target] entries or
[target, source, phase-out count] links for a particular phase-out. -/
def phUntilTag : Nat := 61

def phaseOutCount (g : Game) (target : Nat) : Nat :=
  g.evs.count (.phasedOut target)

def phaseUntilLinkActive (g : Game) (target : Nat) (count : Int) : Bool :=
  g.out.contains (target, true) && Int.ofNat (phaseOutCount g target) == count

theorem phaseUntilLinkActive_later (g : Game) (target count : Nat)
    (later : count < phaseOutCount g target) :
    phaseUntilLinkActive g target (Int.ofNat count) = false := by
  have different : Int.ofNat (phaseOutCount g target) ≠ Int.ofNat count :=
    fun equal => (Nat.ne_of_gt later) (Int.ofNat.inj equal)
  have mismatch : (Int.ofNat (phaseOutCount g target) == Int.ofNat count) = false :=
    beq_eq_false_iff_ne.mpr different
  simp only [phaseUntilLinkActive, mismatch, Bool.and_false]

/-- 610.4a: an expired link does not affect a later instance of phasing. -/
def phUntil (g : Game) (i : Nat) : Bool :=
  (g.ext phUntilTag).any fun row =>
    match row with
    | [id] => id == Int.ofNat i
    | [id, _, count] => id == Int.ofNat i && phaseUntilLinkActive g i count
    | _ => false

theorem phUntil_of_active_link (g : Game) (target source count : Nat)
    (registered : [Int.ofNat target, Int.ofNat source, Int.ofNat count] ∈ g.ext phUntilTag)
    (active : phaseUntilLinkActive g target (Int.ofNat count) = true) :
    phUntil g target = true := by
  apply List.any_eq_true.mpr
  refine ⟨_, registered, ?_⟩
  simp
  exact active

/-- permanents of the active player or team that phased out DIRECTLY: they phase in (702.26h); W3: not those
departed player. The next untap actually taken can phase their objects in. -/
@[simp] def phaseMissedTurnTag : Nat := 189

/-- Departed seats crossed by an ordinary move to the next turn. -/
def missedTurnSeats (g : Game) (n previous next : Nat) : List Nat :=
  let span := (next + n - previous) % n
  (List.range (if span = 0 then n else span)).filterMap fun offset =>
    let seat := (previous + offset) % n
    if offset != 0 && (g.pls[seat]?).any (·.lost) then some seat else none

def phaseMissedTurnRows (g : Game) (n previous next : Nat) : List (List Int) :=
  let seats := (missedTurnSeats g n previous next).map fun seat => [Int.ofNat seat]
  seats ++ (g.ext phaseMissedTurnTag).filter (fun row => !seats.contains row)

def phaseReturnDue (g : Game) (active : Nat) (o : GO) : Bool :=
  let seat := phaseReturnSeat g o
  if (g.pls[seat]?).any (·.lost) then (g.ext phaseMissedTurnTag).contains [(seat : Int)]
  else seatAllowed g active seat

def comingIn (g : Game) (pl : Nat) : List Nat :=
  (g.objs.filter fun o =>
    o.zone == .phased && phaseReturnDue g pl o &&
      g.out.contains (o.p.id, true) && !phUntil g o.p.id).map (·.p.id)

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
    simp only [Bool.and_eq_true] at h1; exact List.contains_iff_mem.mp h1.1.2, by simp⟩
  rw [← he] at this; simp_all

/-- 702.26d: the phasing event changes no object's identity or characteristics (only the phased-out
status) and emits no event -/
theorem phaseEvent_objs (hasPh skip) (g : Game) (pl) :
    (phaseEvent hasPh skip g pl).objs.map (·.p) = g.objs.map (·.p) ∧ (phaseEvent hasPh skip g pl).evs = g.evs := by
  unfold phaseEvent; split
  · exact ⟨rfl, rfl⟩
  · exact ⟨(phaseOut_objs _ _).1.trans (phaseIn_objs _ _).1, rfl⟩

end CR.Gm
