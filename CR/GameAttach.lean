import CR.GameTap
/-!
# 701.3 attach in the loop: 303.4d/j, 301.5c, 701.3b-c

`attachG g a t` = "attach permanent a to permanent t" (an instruction of the effect language,
`EffI.attach`, and the last step of an Aura spell resolving, GameValidStack.auraRes).
* 303.4d an Aura can't enchant itself; 301.5c an Equipment can't equip itself (same check)
* 301.5c an Equipment that's also a creature can't equip (reconfigure aside: GAPS)
* 303.4j/701.3b an attempt to attach where it can't legally go does nothing;
  attaching to what it is already attached to does nothing
* 701.3c a real attach gives a new timestamp (the game counter value, 613.7e)
-/
namespace CR.Gm
open CR

/-- 303.4d / 301.5c: may permanent `a` become attached to permanent `h` -/
def attachLegal (a h : GO) : Bool :=
  a.p.id != h.p.id && (a.p.aura || !a.p.creatureOrBattle)

def attachF (g : Game) (t : Nat) (x : GO) : GO :=
  { x with p := { x.p with attached := some t, ts := g.fresh } }

def attachG (g : Game) (a t : Nat) : Game :=
  match findBf g a, findBf g t with
  | some o, some h => if attachLegal o h && o.p.attached != some t then onObj g a (attachF g t) else g
  | _, _ => g

theorem attachG_cases (g : Game) (a t : Nat) : attachG g a t = g ∨ attachG g a t = onObj g a (attachF g t) := by
  unfold attachG; split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem attachF_id (g : Game) (t : Nat) (x : GO) : (attachF g t x).p.id = x.p.id ∧ (attachF g t x).zone = x.zone := ⟨rfl, rfl⟩

/-- 303.4j / 701.3b: an attach that isn't legal does nothing -/
theorem attach_illegal (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hl : attachLegal o h = false) : attachG g a t = g := by
  simp [attachG, ho, hh, hl]

/-- 303.4d: an Aura (or anything) can't be attached to itself: attaching a to a does nothing -/
theorem attach_self (g : Game) (a : Nat) : attachG g a a = g := by
  unfold attachG; split
  · rename_i o h ho hh
    have e1 := (List.find?_some ho); have e2 := (List.find?_some hh)
    simp only [Bool.and_eq_true, beq_iff_eq] at e1 e2
    have : attachLegal o h = false := by simp [attachLegal, e1.1, e2.1]
    simp [this]
  · rfl

/-- 301.5c: an Equipment that's also a creature (not an Aura) can't become attached -/
theorem attach_creature (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (ha : o.p.aura = false) (hc : o.p.creatureOrBattle = true) : attachG g a t = g :=
  attach_illegal g a t o h ho hh (by simp [attachLegal, ha, hc])

/-- 701.3a: a legal attach puts a onto t (the object a, on the battlefield, now names t) -/
theorem attach_does (g : Game) (a t : Nat) (o h : GO) (ho : findBf g a = some o) (hh : findBf g t = some h)
    (hl : attachLegal o h = true) (hn : o.p.attached ≠ some t) :
    ∃ x ∈ (attachG g a t).objs, x.p.id = a ∧ x.zone = .battlefield ∧ x.p.attached = some t := by
  have hm := List.mem_of_find?_eq_some ho
  have e1 := List.find?_some ho
  simp only [Bool.and_eq_true, beq_iff_eq] at e1
  have hz : o.zone = .battlefield := by simpa [onBf] using e1.2
  have hn' : (o.p.attached != some t) = true := by simpa using hn
  simp only [attachG, ho, hh, hl, hn', Bool.and_self, ite_true, onObj, List.mem_map]
  exact ⟨attachF g t o, ⟨o, hm, by simp [e1.1, hz]⟩, e1.1, hz, rfl⟩

end CR.Gm
