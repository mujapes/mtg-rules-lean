import CR.GameValidStackP4
import CR.CounterLoop
/-!
# 707.10 copying a spell on the loop's stack (R84, GAPS 336 (4))

No new effect: the loop already copies stack objects. A resolving entry x whose card-data table gives
`cpy x = some t` runs `copyWG` after its effect part (`effCC`, GameValidStackP4); every loop entry
(`rrun`, `crun`, `drun`, ...) is parameterised by that `cpy` function, so it is the extension point.
Here: the general facts about that copy, and conspire (702.78a) / demonstrate (702.144a) as card data.
-/

namespace CR.CopySpellLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CounterLoop

/-- the object copyWG puts on the stack -/
def copyObj (s : WG) (c : Option Nat) (o : GO) : GO :=
  spellCopyObject s c o

theorem copyWG_eq (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    copyWG s t c = { s with g := { s.g with objs := s.g.objs ++ [copyObj s c o], fresh := s.g.fresh + 1,
                                            ext := copySpellCastExt s.g t },
                            stack := (s.g.fresh, 0) :: s.stack
                            spellCopies := (s.g.fresh, spellCopyOrigin s t) :: s.spellCopies } := by
  simp [copyWG, hc, hf, copyObj]

/-- 707.10 + 707.2: the copy is a NEW stack object on top of the stack (fresh id), marked a copy, not a
token, controlled by the copying entry's controller, with the original's copiable values -/
theorem copy_on_top (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    (copyWG s t c).stack = (s.g.fresh, 0) :: s.stack ∧ (copyWG s t c).g.fresh = s.g.fresh + 1 ∧
    ∃ x ∈ (copyWG s t c).g.objs, x.p.id = s.g.fresh ∧ x.zone = .stack ∧ x.copy = true ∧ x.token = false ∧
      x.p.ctrl = c.getD o.p.ctrl ∧
      let values := spellCopyValues s.g o
      { x.p with id := values.id, ctrl := values.ctrl, bctl := values.bctl, des := values.des } = values := by
  have hz := (List.find?_some hf); simp only [Bool.and_eq_true, beq_iff_eq] at hz
  rw [copyWG_eq s t c o hc hf]
  refine ⟨rfl, rfl, copyObj s c o, by simp, rfl, hz.2, rfl, rfl, rfl, ?_⟩
  simp only [copyObj, spellCopyObject]

/-- 707.2: the copy of a face-down spell is a face-up spell with the
source's face-down creature characteristics. -/
theorem copy_face_down_profile (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (profile : s.g.down.find? (·.1 == t) = some (t, pt, bits))
    (freshFace : downNow s.g s.g.fresh = false) :
    downNow (copyWG s t c).g s.g.fresh = false ∧
    spellUsesFaceDownProfile (copyWG s t c).g s.g.fresh = true ∧
    ∃ x ∈ (copyWG s t c).g.objs, x.p.id = s.g.fresh ∧ x.p.name = 0 ∧
      x.p.color = 0 ∧ x.p.ctype = 2 ^ SB.CT.creature ∧ x.p.cpt = some pt ∧
      x.nrm = none ∧ x.alt = [] := by
  have id := (List.find?_some hf)
  simp only [Bool.and_eq_true, beq_iff_eq] at id
  have down : downNow s.g t = true := by
    exact List.any_eq_true.mpr ⟨(t, pt, bits), List.mem_of_find?_eq_some profile, by simp⟩
  rw [copyWG_eq s t c o hc hf]
  refine ⟨freshFace, ?_, copyObj s c o, by simp, rfl, ?_⟩
  · simp [spellUsesFaceDownProfile, copySpellCastExt, resolvingDelayTag, faceDownSpellCopyTag, evokePaidTag, down]
  · simp [copyObj, spellCopyObject, spellCopyValues, id.1, down, fdP, profile]

/-- 903.3 / 707.10: copying never makes the new spell a commander. -/
theorem copy_has_no_commander_designation (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (copyWG s t c).g.objs, x.p.id = s.g.fresh ∧ x.cmdr = none := by
  rw [copyWG_eq s t c o hc hf]
  exact ⟨copyObj s c o, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩

/-- 707.10: the copy is put on the stack, not cast: no event at all (so no cast trigger, 603.2) -/
theorem copy_not_cast (s : WG) (t : Nat) (c : Option Nat) : (copyWG s t c).g.evs = s.g.evs := by
  unfold copyWG; split <;> first | rfl | (split <;> rfl)

/-- 608.3f via CounterLoop.copy_becomes_token: when the copy (of a permanent spell) resolves to the
battlefield it becomes a token. Hypothesis on this state only: no object already has the fresh id. -/
theorem copy_resolves_token (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hfr : ∀ y ∈ s.g.objs, y.p.id ≠ s.g.fresh) :
    ∃ x ∈ (moveStackObj (copyWG s t c).g s.g.fresh .battlefield).objs,
      x.token = true ∧ x.zone = .battlefield ∧ x.p.id = s.g.fresh + 1 := by
  have hz := (List.find?_some hf); simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hn : s.g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = none := by
    rw [List.find?_eq_none]; intro y hy; simp [hfr y hy]
  have h2 : (copyWG s t c).g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = some (copyObj s c o) := by
    rw [copyWG_eq s t c o hc hf]; simp [List.find?_append, hn, copyObj, spellCopyObject, hz.2]
  have := copy_becomes_token (copyWG s t c).g s.g.fresh _ h2 (by simp [copyObj, spellCopyObject])
  rw [copyWG_eq s t c o hc hf] at this ⊢; exact this

/-- the resolving entry with a copy target copies exactly after its effect part -/
theorem effCC_copy (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (x : Nat × Nat) (s : WG) (t : Nat)
    (h : (tbl x).2.2 = some t) :
    effCC tbl x s = copyWG (effC (fun y => ((tbl y).1, (tbl y).2.1)) x s) t
      (ctlOf (effC (fun y => ((tbl y).1, (tbl y).2.1)) x s).g x.1) := by
  simp [effCC, h]

/-! ## Card data -/

/-- 702.78a conspire / 702.144a demonstrate: the cast trigger `trig` (put on the stack only when the
conspire cost was paid / the player chose to demonstrate; Rules.xcast) copies the spell `sp` -/
def copyOn (trig sp : Nat) (base : (Nat × Nat) → Option Nat) : (Nat × Nat) → Option Nat :=
  fun x => if x.1 = trig then some sp else base x

/-- conspire/demonstrate: resolving the trigger puts a copy of the spell on top of the stack, not cast,
controlled by the trigger's controller -/
theorem copyOn_resolves (e : (Nat × Nat) → EffI) (ctr base : (Nat × Nat) → Option Nat) (trig sp i : Nat) (s : WG) :
    effCC (fun y => (e y, ctr y, copyOn trig sp base y)) (trig, i) s =
      copyWG (effC (fun y => (e y, ctr y)) (trig, i) s) sp (ctlOf (effC (fun y => (e y, ctr y)) (trig, i) s).g trig) := by
  simp [effCC, copyOn]

/-- other entries keep their own copy behaviour -/
theorem copyOn_other (trig sp : Nat) (base : (Nat × Nat) → Option Nat) (x : Nat × Nat) (h : x.1 ≠ trig) :
    copyOn trig sp base x = base x := by
  simp [copyOn, h]

end CR.CopySpellLoop
