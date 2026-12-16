import CR.GameLeaveAll
import CR.LossEvents
/-!
# 603.10c/603.10d events produced by the loop: losing control, becoming unattached (R30, GAPS 318)

R30 hubs:
* `GameLeaveAll.ctlW` (613.1b control recomputation at the end of every input) now logs
  `Event.ctlLost o pl` for every permanent whose controller changes, naming the old controller
  (`ctlLostEvs`; 603.10d "leaves-control" abilities look back).
* `Gm.step` (the SBA round) logs `Event.unattached o h` for every permanent it unattaches from h
  (704.5n Equipment/Fortification, 704.5p other attached permanents; `unattEvs`), and the round's
  trigger list in `wstep` includes them (603.10c).
Theorems:
* ctlLost_mem: exactly the battlefield objects whose recomputed controller differs, old controller named
* ctlW_evs / ctl_same_no_event: the log grows by those events only; no change, no event
* unatt_mem: exactly the permanents the round unattaches (they stay: not dying), with the old host
* step_unatt_logged: the SBA round's log contains them
Still open (GAPS 318): phasing has no step in the loop (502.1), so phasedOut is not produced.
-/
namespace CR.ControlEvents
open CR CR.Gm CR.GameLeaveAll CR.GameValid

theorem ctlLost_mem (g : Game) (i p : Nat) :
    Event.ctlLost i p ∈ ctlLostEvs g ↔
      ∃ o ∈ g.objs, o.zone = .battlefield ∧ (ctlO g o).p.ctrl ≠ o.p.ctrl ∧ o.p.id = i ∧ o.p.ctrl = p := by
  simp only [ctlLostEvs, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Event.ctlLost.injEq]
  constructor
  · rintro ⟨o, ⟨ho, hz, hc⟩, hi, hp⟩; exact ⟨o, ho, hz, hc, hi, hp⟩
  · rintro ⟨o, ho, hz, hc, hi, hp⟩; exact ⟨o, ⟨ho, hz, hc⟩, hi, hp⟩

/-- THEOREM (603.10d): the recomputation adds exactly its control-loss events to the log -/
theorem ctlW_evs (s : WG) : (ctlW s).g.evs = s.g.evs ++ ctlLostEvs s.g := rfl

/-- THEOREM: if no controller changes, nothing is logged -/
theorem ctl_same_no_event (g : Game) (h : ∀ o ∈ g.objs, o.zone = .battlefield → (ctlO g o).p.ctrl = o.p.ctrl) :
    ctlLostEvs g = [] := by
  simp only [ctlLostEvs, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, not_and, Decidable.not_not]
  exact h

/-- Re-evaluate layer 2 from the recorded default controller. The
stored current controller must not itself stand in for an expired effect. -/
def controllerAfterExpiry (g : Game) (o : GO) : Nat :=
  ctlLive g { o with p := { o.p with ctrl := baseCtl o } }

def controlExpiryDue (g : Game) (o : GO) : Bool :=
  onBf o && liveP g o.p.ctrl && lostAt g (baseCtl o) && !liveP g (controllerAfterExpiry g o)

def exileOnControlExpiry (g : Game) : List Nat :=
  (g.objs.filter (controlExpiryDue g)).map (·.p.id)

/-- 800.4c: an expiry procedure can run these exiles as part of
the control change, independently of the state-based action window. -/
def controlExpiryExiles : EffI :=
  ReplGame.lookL exileOnControlExpiry fun ids =>
    ids.foldr (fun id rest => .seq (.leave id .exile) rest) (.prims 0 [])

theorem controlExpiry_keeps_live_override (g : Game) (o : GO)
    (remaining : liveP g (controllerAfterExpiry g o) = true) : controlExpiryDue g o = false := by
  simp [controlExpiryDue, remaining]

theorem controlExpiry_due_includes (g : Game) (o : GO) (present : o ∈ g.objs)
    (field : onBf o = true) (controller : liveP g o.p.ctrl = true)
    (departed : lostAt g (baseCtl o) = true)
    (noRemaining : liveP g (controllerAfterExpiry g o) = false) :
    o.p.id ∈ exileOnControlExpiry g := by
  exact List.mem_map_of_mem (List.mem_filter.mpr
    ⟨present, by simp [controlExpiryDue, field, controller, departed, noRemaining]⟩)

private def controlExpiryExample (overridden : Bool) : Game :=
  let permanent : SB.Perm :=
    { id := 1, ctrl := 1, bctl := some 0, name := 7, tough := 2, damage := 0,
      dt := false, legend := false, ctype := 2 ^ SB.CT.creature, creatureOrBattle := true }
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .battlefield, owner := 1, p := permanent }],
    pls := [{ live with lost := true }, live], fresh := 2,
    ctleffs := if overridden then [(1, 1, .game)] else [] }

#guard
  let unsupported := (ReplGame.replT controlExpiryExiles).run (controlExpiryExample false)
  let supported := (ReplGame.replT controlExpiryExiles).run (controlExpiryExample true)
  (objById unsupported 2).any (·.zone == .exile) &&
    (objById supported 1).any (·.zone == .battlefield)

theorem unatt_mem (g : Game) (i h : Nat) :
    Event.unattached i h ∈ unattEvs g ↔
      ∃ o ∈ g.objs, onBf o = true ∧ SB.dies (bfView g) o.p = false ∧ SB.unatt (bfView g) o.p = true ∧
        o.p.attached = some h ∧ o.p.id = i := by
  simp only [unattEvs, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, e⟩
    split at e
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      cases ha : o.p.attached with
      | none => rw [ha] at e; cases e
      | some h' =>
        rw [ha] at e; simp only [Option.map_some, Option.some.injEq, Event.unattached.injEq] at e
        exact ⟨o, ho, hc.1.1, hc.1.2, hc.2, by rw [ha, e.2], e.1⟩
    · cases e
  · rintro ⟨o, ho, hb, hd, hu, ha, hi⟩
    refine ⟨o, ho, ?_⟩
    rw [if_pos (by simp [hb, hd, hu]), ha, hi]; rfl

/-- THEOREM (704.5n/p, 603.10c): the SBA round logs every unattachment it makes -/
theorem step_unatt_logged (g : Game) (ha : applies g = true) (e : Event) (he : e ∈ unattEvs g) :
    e ∈ (step g).sevs := by
  simp only [step, ha, if_true, List.mem_append]
  exact .inr he

#guard
  let p : SB.Perm :=
    { id := 1, ctrl := 0, name := 7, tough := 2, damage := 0, dt := false, legend := false }
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let before : Game :=
    { objs := [{ zone := .battlefield, p := p }]
      pls := [live, live, live], fresh := 2 }
  let changes := EffI.seq (.control 1 1) (.seq (.control 1 2) (.control 1 2))
  let after := (ReplGame.replT changes).run before
  after.evs == [.ctlLost 1 0, .ctlLost 1 1] &&
    (objById after 1).any (fun o => o.p.ctrl == 2)

end CR.ControlEvents
