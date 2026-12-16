import CR.GameLeaveAll
/-!
# 702.26b/f/k/n on the loop: durations and leaving players (R33 core pass (c))

* 702.26b for "for as long as" conditions: every duration test (DDur.on for control effects,
  KE.alive for layer-6 keyword effects, DT.alive for delayed triggers) reads `liveObjs g`, the
  objects minus the phased-out ones, so a phased-out permanent does not count for any condition.
* 702.26f: the untap step's phasing event ends (removes) every control and keyword effect whose
  "for as long as" condition fails after the permanents phased out (GameValidAllP1.phEnd), so a
  permanent phasing back in is not affected by them again.
* 702.26k: a leaving player's phased-out permanents leave the game with the player (800.4a purge
  removes every object they own, whatever its zone), with no zone-change event (nothing triggers).
* 702.26n: a normal turn crossing a departed seat makes its directly phased-out objects eligible for the next untap.
-/
namespace CR.PhaseDur
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

/-- THEOREM (702.26b): no "for as long as" condition sees a phased-out permanent -/
theorem live_not_phased (g : Game) (o : GO) (h : o ∈ liveObjs g) : o.zone ≠ .phased := by
  have := (List.mem_filter.mp h).2; simpa using this

/-- THEOREM: every object that is not phased out is seen -/
theorem live_keeps (g : Game) (o : GO) (ho : o ∈ g.objs) (hz : o.zone ≠ .phased) : o ∈ liveObjs g :=
  List.mem_filter.mpr ⟨ho, by simpa using hz⟩

/-- THEOREM (702.26b): a condition decides the same with or without the phased-out permanents added -/
theorem on_while (g : Game) (c : List GO → List SB.Pl → Bool) : DDur.on g (.while c) = c (liveObjs g) g.pls := rfl

/-- THEOREM (702.26f, 611.2b): after the phasing event every remaining control effect's duration is running -/
theorem phEnd_ctl_on (g : Game) (e) (h : e ∈ (phEnd g).ctleffs) : DDur.on g e.2.2 = true :=
  (List.mem_filter.mp h).2

/-- THEOREM (702.26f): a control effect whose "for as long as" condition failed at the phasing event is gone -/
theorem phEnd_ctl_ended (g : Game) (e) (h : DDur.on g e.2.2 = false) : e ∉ (phEnd g).ctleffs := fun hm => by
  have := phEnd_ctl_on g e hm; rw [h] at this; exact Bool.false_ne_true this

/-- THEOREM (702.26f): the same for layer-6 keyword effects -/
theorem phEnd_kw_ended (g : Game) (k : KE) (h : KE.alive g k = false) : k ∉ (phEnd g).kweffs := fun hm => by
  have := (List.mem_filter.mp hm).2; rw [h] at this; exact Bool.false_ne_true this

/-- THEOREM: effects without a "for as long as" duration are untouched -/
theorem phEnd_ctl_keeps (g : Game) (e) (he : e ∈ g.ctleffs) (hd : DDur.on g e.2.2 = true) : e ∈ (phEnd g).ctleffs :=
  List.mem_filter.mpr ⟨he, hd⟩

/-- THEOREM (702.26f, the common case 611.2b "for as long as o remains on the battlefield"): an effect
tied to a permanent ends when it phases out -/
theorem tie_phased (g : Game) (o : Nat) (h : ∀ x ∈ g.objs, x.p.id = o → x.zone = .phased) :
    DDur.on g (DDur.tie o) = false := by
  simp only [DDur.on, DDur.tie, liveObjs, List.any_eq_false, List.mem_filter]
  intro x ⟨hx, _⟩ hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have := h x hx hc.1; rw [this] at hc; exact absurd hc.2 (by decide)

/-- THEOREM (702.26k, 800.4a): every object a leaving player owns, phased out or not, leaves the game -/
theorem purge_owned (pl : Nat) (s : WG) (o : GO) (h : o ∈ (purge pl s).g.objs) : o.owner ≠ pl := by
  simp only [purge, leaveObjs_eq, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := h
  simp only [bne_iff_ne, ne_eq] at hx; unfold back; split <;> exact hx

private def isZoneChange : Event → Bool
  | .zone .. => true
  | _ => false

private theorem reveal_keeps_zone_events (cards : List Nat) (g : Game) :
    (cards.foldl RevealLoop.revealOne g).evs.filter isZoneChange = g.evs.filter isZoneChange := by
  induction cards generalizing g with
  | nil => rfl
  | cons id cards ih =>
    rw [List.foldl_cons, ih]
    unfold RevealLoop.revealOne
    split <;> simp [Ext.put, Ext.emit, isZoneChange]

/-- 702.26k: a phased-out permanent leaves with its owner without a zone-change event. -/
theorem purge_evs (pl : Nat) (s : WG) :
    (purge pl s).g.evs.filter isZoneChange = s.g.evs.filter isZoneChange := by
  unfold purge revealDepartingForetold
  exact reveal_keeps_zone_events _ _

theorem phased_departed_return_due (g : Game) (active : Nat) (o : GO)
    (departed : (g.pls[phaseReturnSeat g o]?).any (·.lost) = true)
    (present : o ∈ g.objs) (out : o.zone = .phased)
    (direct : (o.p.id, true) ∈ g.out) (unrestricted : phUntil g o.p.id = false)
    (missed : [(phaseReturnSeat g o : Int)] ∈ g.ext phaseMissedTurnTag) :
    o.p.id ∈ comingIn g active := by
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨present, by
    simpa [out, direct, phaseReturnDue, departed, unrestricted] using missed⟩

private def phaseDepartureExample : WG :=
  let farSide : SB.Perm :=
    { id := 4, ctrl := 1, tough := 2, damage := 0, dt := false, legend := false, name := 4 }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let before : Game :=
    { objs := [{ zone := .battlefield, owner := 0, p := farSide }]
      pls := [player, { player with lost := true }, player], fresh := 5 }
  purge 1 { g := phaseOut before [4] }

example :
    let departed := phaseDepartureExample.g
    ((objById departed 4).map (phaseReturnSeat departed), comingIn departed 0) =
      (some 1, []) := by decide

example :
    let previous : FS := {
      pos := ⟨1, 0, .cleanup⟩
      ps := { s := phaseDepartureExample, active := 0, holder := 0, passes := 0 } }
    let progressed := (withXqT [] 3 ⟨2, 2, .untap⟩ previous).g
    (comingIn progressed 2, (findBf (phStep 2 progressed) 4).map (·.p.ctrl)) =
      ([4], some 0) := by decide

end CR.PhaseDur
