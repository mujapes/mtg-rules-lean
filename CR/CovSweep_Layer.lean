import CR.PTStatic
import CR.GameAttach
/-!
# Sweep: characteristic-defining P/T abilities on the machine's layer rule (208.2a)

The machine's P/T rule (PTStatic.ptS / GameLayers.refresh, 604.3) collects layer effects from the static
abilities of permanents on the battlefield (Gm.staticEffs) and, for objects in every other zone, their
own characteristic-defining abilities (Gm.cdaZ: only effects on the object itself in layer 7a).
-/
namespace CR.CovSweep_Layer
open CR CR.Gm

/-- THEOREM (208.2a, 604.3): a "[this creature's] power and toughness are each equal to ..." ability (a
layer-7a effect of the object on itself) functions in every zone: off the battlefield the P/T rule takes
it from cdaZ, on the battlefield from the static abilities -/
theorem cda_every_zone (sab : Nat → List Sab) (g : Game) (src : GO) (s : Sab) (f : Int × Int → Int × Int)
    (hs : s ∈ abNow sab g src.p) (ho : src ∈ g.objs) (he : (src.p.id, Layer.ptCDA, f) ∈ s g src) :
    (onBf src = false → ∃ c : CEff (Int × Int), (src.p.id, c) ∈ cdaZ sab g ∧ c.layer = .ptCDA ∧ c.f = f) ∧
    (onBf src = true → ∃ c : CEff (Int × Int), (src.p.id, c) ∈ staticEffs sab g ∧ c.layer = .ptCDA ∧ c.f = f) := by
  constructor
  · intro hb
    refine ⟨{ layer := .ptCDA, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, f := f }, ?_, rfl, rfl⟩
    unfold cdaZ
    refine List.mem_flatMap.mpr ⟨src, List.mem_filter.mpr ⟨ho, by simp [hb]⟩, ?_⟩
    refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
    refine List.mem_map.mpr ⟨(src.p.id, Layer.ptCDA, f), List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩
  · intro hb
    obtain ⟨⟨s', i⟩, hm, rfl⟩ : ∃ x ∈ (abNow sab g src.p).zipIdx, x.1 = s := by
      obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hs
      exact ⟨(s, i), List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [hx]⟩, rfl⟩
    refine ⟨{ layer := .ptCDA, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, pos := i, f := f }, ?_, rfl, rfl⟩
    unfold staticEffs
    refine List.mem_flatMap.mpr ⟨src, List.mem_filter.mpr ⟨ho, hb⟩, ?_⟩
    refine List.mem_flatMap.mpr ⟨(s', i), hm, ?_⟩
    exact List.mem_map.mpr ⟨(src.p.id, Layer.ptCDA, f), he, rfl⟩

/-- 405.6b: the layer calculation supplies static effects to the current
power/toughness reader while preserving the priority stack and waiting list. -/
theorem static_layer_no_stack (base sab ds) (s : WG) :
    let updated := { s with g := lay s.tyOf s.ty (PTStatic.ptS base sab ds) s.g }
    updated.stack = s.stack ∧ updated.pend = s.pend ∧
      updated.g.objs = s.g.objs.map (layo s.tyOf s.ty (PTStatic.ptS base sab ds) s.g) := by
  exact ⟨rfl, rfl, by simp [lay, setPT, setTY, layo, List.map_map]⟩

/-- A legal reattachment changes the sole recipient of the source's
attached-object modifier to the new host. -/
theorem attached_modifier_follows (g : Game) (source former host : Nat) (a b : GO) (x y : Int)
    (found : findBf g source = some a) (target : findBf g host = some b)
    (legal : attachLegal a b = true) (unprotected : protFrom g b a.p = false)
    (reachable : attachmentHostInRange g a.p b.p = true)
    (attached : a.p.attached = some former) (other : former ≠ host) :
    (attachedGets x y g a).map (·.1) = [former] ∧
      ∃ moved ∈ (attachG g source host).objs, moved.p.id = source ∧
        (attachedGets x y (attachG g source host) moved).map (·.1) = [host] := by
  refine ⟨by simp [attachedGets, attached], ?_⟩
  have newHost : a.p.attached ≠ some host := by simp [attached, other]
  obtain ⟨moved, member, id, _, now⟩ := attach_does g source host a b found target legal unprotected newHost reachable
  exact ⟨moved, member, id, by simp [attachedGets, now]⟩

end CR.CovSweep_Layer

namespace CR.CovSweep_Layer
open CR CR.Gm

/-- the static ability every Equipment has from its hone counters (kind code k): the creature it is
attached to gets +1/+0 for each -/
def honeGets (k : Nat) : Sab := fun _ src =>
  match src.p.attached with
  | some t => [(t, .ptMod, fun pt => (pt.1 + (src.p.ctrs.count k : Int), pt.2))]
  | none => []

/-- THEOREM (122.1j): an Equipment on the battlefield attached to t with n hone counters puts into the
machine's layer effects (staticEffs, read by the P/T rule) a layer-7c effect on t giving +n/+0 -/
theorem hone_gives (sab : Nat → List Sab) (g : Game) (src : GO) (k t : Nat)
    (hs : honeGets k ∈ abNow sab g src.p) (ho : src ∈ g.objs) (hb : onBf src = true) (ha : src.p.attached = some t) :
    ∃ c : CEff (Int × Int), (t, c) ∈ staticEffs sab g ∧ c.layer = .ptMod ∧
      ∀ pt : Int × Int, c.f pt = (pt.1 + (src.p.ctrs.count k : Int), pt.2) := by
  obtain ⟨⟨s', i⟩, hm, hs'⟩ : ∃ x ∈ (abNow sab g src.p).zipIdx, x.1 = honeGets k := by
    obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hs
    exact ⟨(honeGets k, i), List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [hx]⟩, rfl⟩
  simp only at hs'; subst hs'
  refine ⟨{ layer := .ptMod, ts := src.p.ts, ap := TsApnap.rank g.pls.length g.apl src.p.ctrl, pos := i, f := fun pt => (pt.1 + (src.p.ctrs.count k : Int), pt.2) }, ?_, rfl, fun _ => rfl⟩
  unfold staticEffs
  refine List.mem_flatMap.mpr ⟨src, List.mem_filter.mpr ⟨ho, hb⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨(honeGets k, i), hm, ?_⟩
  refine List.mem_map.mpr ⟨(t, Layer.ptMod, fun pt => (pt.1 + (src.p.ctrs.count k : Int), pt.2)), ?_, rfl⟩
  simp [honeGets, ha]

end CR.CovSweep_Layer
