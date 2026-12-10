import CR.GameEff
/-!
# 701.69 heal on the loop's effect primitives (R24, GAPS 319)

R24 hub edit (GameEff): `Prim.heal t n` removes up to n marked damage from the permanent t
(701.69a). "Is healed" (all of it) is `heal t n` with n at least the marked damage (heal_all).
It is an instruction like the others: on an object that is gone it does nothing (608.2b), zero
does nothing, it creates/moves no object and emits no event (the CR has no "is healed" trigger).

* 701.69a  marked damage goes down by n, not below zero (heal_damage), all of it if n is enough
* 608.2b   a gone object: nothing happens (heal_gone)
* 400.7    no zone change, no new object (heal_ids); other objects untouched (heal_other)
-/
namespace CR.HealLoop
open CR CR.Gm

theorem heal_eq (src : Nat) (g : Game) (t n : Nat) :
    prim src g (.heal t n) = if n = 0 ∨ !present g t then g else
      onObj g t (fun o => { o with p := { o.p with damage := o.p.damage - n } }) := rfl

theorem heal_zero (src : Nat) (g : Game) (t : Nat) : prim src g (.heal t 0) = g := by simp [heal_eq]

/-- 608.2b: healing a permanent that is gone does nothing -/
theorem heal_gone (src : Nat) (g : Game) (t n : Nat) (h : present g t = false) : prim src g (.heal t n) = g := by
  simp [heal_eq, h]

/-- no event (only the marked damage changes) -/
theorem heal_evs (src : Nat) (g : Game) (t n : Nat) : (prim src g (.heal t n)).evs = g.evs := by
  rw [heal_eq]; split <;> rfl

/-- 400.7: no object moves or is created -/
theorem heal_ids (src : Nat) (g : Game) (t n : Nat) :
    (prim src g (.heal t n)).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) :=
  (prim_keeps_ids src g _).1

/-- 701.69a: every battlefield object with id t has n less marked damage (not below 0) -/
theorem heal_damage (src : Nat) (g : Game) (t n : Nat) (hp : present g t = true) :
    (prim src g (.heal t n)).objs = g.objs.map (fun o =>
      if o.p.id == t && o.zone == .battlefield then { o with p := { o.p with damage := o.p.damage - n } } else o) := by
  rw [heal_eq]; by_cases hn : n = 0
  · subst hn; simp only [true_or, if_true]
    conv => lhs; rw [← List.map_id g.objs]
    apply List.map_congr_left; intro o _; split <;> simp
  · simp only [hn, hp, false_or, Bool.not_true, Bool.false_eq_true, if_false]; rfl

/-- 701.69a "is healed": with n at least its marked damage, the permanent has no marked damage -/
theorem heal_all (src : Nat) (g : Game) (t n : Nat) (hp : present g t = true) (o : GO) (ho : o ∈ g.objs)
    (hid : o.p.id = t) (hz : o.zone = .battlefield) (hn : o.p.damage ≤ n) :
    { o with p := { o.p with damage := 0 } } ∈ (prim src g (.heal t n)).objs := by
  rw [heal_damage src g t n hp]
  have : o.p.damage - n = 0 := by omega
  exact List.mem_map.2 ⟨o, ho, by simp [hid, hz, this]⟩

/-- other permanents are untouched -/
theorem heal_other (src : Nat) (g : Game) (t n : Nat) (hp : present g t = true) (o : GO) (ho : o ∈ g.objs)
    (hid : o.p.id ≠ t) : o ∈ (prim src g (.heal t n)).objs := by
  rw [heal_damage src g t n hp]
  exact List.mem_map.2 ⟨o, ho, by simp [hid]⟩

/-- two heals add up (n then m = n + m) -/
theorem heal_twice (src : Nat) (g : Game) (t n m : Nat) (hp : present g t = true) (hn : n ≠ 0) (hm : m ≠ 0) :
    (prim src (prim src g (.heal t n)) (.heal t m)).objs = (prim src g (.heal t (n + m))).objs := by
  have hp' : present (prim src g (.heal t n)) t = true := by
    unfold present at hp ⊢; rw [List.any_eq_true] at hp ⊢
    obtain ⟨o, ho, h⟩ := hp
    rw [heal_damage src g t n (by unfold present; exact List.any_eq_true.2 ⟨o, ho, h⟩)]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, List.mem_map.2 ⟨o, ho, rfl⟩, by simp [h.1, h.2]⟩
  rw [heal_damage _ _ t m hp', heal_damage src g t n hp, heal_damage src g t (n + m) hp, List.map_map]
  apply List.map_congr_left; intro o _
  by_cases h : (o.p.id == t && o.zone == .battlefield) = true
  · simp only [Function.comp, h, if_true]; simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2, Nat.sub_sub]
  · simp only [Function.comp, h, Bool.false_eq_true, if_false]

end CR.HealLoop
