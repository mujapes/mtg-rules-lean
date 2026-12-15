import CR.GameValidP3
/-!
# 303.4e / 301.5b-c: control of an Aura or Equipment and of what it is attached to are
independent, on the loop's control effect (R19)

`EffI.control t pl` (613.1b gain control) rewrites only the battlefield object with id t.

* 303.4e  changing control of the enchanted object doesn't change control of the Aura, and vice
          versa (control_other: every other object is untouched; control_attached: the object
          that changes controller keeps what it is attached to)
* 301.5b/c the same for Equipment: control of the creature does not unattach it
          (control_host_keeps_attachment: an attachment of t stays attached to t with its own
          controller)
* 303.4b/301.5a "enchanted"/"equipped" = the permanent named by `attached` (unchanged by control)
-/
namespace CR.AttachControl
open CR CR.Gm CR.GameValid

theorem gainCtl_attached (p : SB.Perm) (pl : Nat) : (gainCtl p pl).attached = p.attached := by
  unfold gainCtl; split <;> rfl

theorem gainCtl_attachedPl (p : SB.Perm) (pl : Nat) : (gainCtl p pl).attachedPl = p.attachedPl := by
  unfold gainCtl; split <;> rfl

/-- the objects after a control effect on t -/
theorem control_objs (g : Game) (t pl : Nat) (hl : liveP g pl = true) (active : phasedEffectTarget g t = false) :
    ((EffI.control t pl).run g).objs =
      g.objs.map fun o => if o.p.id == t && o.zone == .battlefield
        then { o with p := gainCtl { o.p with bctl := some (baseCtl o) } pl } else o := by
  simp [EffI.run, hl, active, onObj]

/-- 303.4e: an object with another id (the Aura, the Equipment, or the host) is untouched -/
theorem control_other (g : Game) (t pl : Nat) (o : GO) (ho : o ∈ g.objs) (hn : o.p.id ≠ t) :
    o ∈ ((EffI.control t pl).run g).objs := by
  simp only [EffI.run]; split
  · exact ho
  · exact List.mem_map.mpr ⟨o, ho, by simp [hn]⟩

/-- the object whose controller changes keeps its attachment (an Aura stays on its host) -/
theorem control_attached (g : Game) (t pl : Nat) (hl : liveP g pl = true) (active : phasedEffectTarget g t = false) :
    ∀ o' ∈ ((EffI.control t pl).run g).objs, ∃ o ∈ g.objs,
      o'.p.id = o.p.id ∧ o'.p.attached = o.p.attached ∧ o'.p.attachedPl = o.p.attachedPl ∧ o'.zone = o.zone := by
  intro o' h
  rw [control_objs g t pl hl active] at h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
  refine ⟨o, ho, ?_⟩
  split
  · exact ⟨by simp, by simp [gainCtl_attached], by simp [gainCtl_attachedPl], rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- 301.5b/303.4e: when the host t changes controller, every Aura/Equipment a attached to it
(a ≠ t) is still attached to t and still has its own controller -/
theorem control_host_keeps_attachment (g : Game) (t pl : Nat) (a : GO) (ha : a ∈ g.objs) (hn : a.p.id ≠ t)
    (hat : a.p.attached = some t) :
    ∃ a' ∈ ((EffI.control t pl).run g).objs, a'.p.attached = some t ∧ a'.p.ctrl = a.p.ctrl :=
  ⟨a, control_other g t pl a ha hn, hat, rfl⟩

/-- 303.4e (vice versa): when the Aura a changes controller, the enchanted object is untouched -/
theorem control_aura_keeps_host (g : Game) (a pl : Nat) (h : GO) (hh : h ∈ g.objs) (hn : h.p.id ≠ a) :
    h ∈ ((EffI.control a pl).run g).objs :=
  control_other g a pl h hh hn

end CR.AttachControl
