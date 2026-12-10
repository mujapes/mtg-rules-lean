import CR.GameValidP3
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: "becomes [designation]" on the machine's own designation effect EffI.desig (701.15b, 701.37b,
701.60, 701.64, 720.3: the effect language's one instruction for designations)

* `desig_already`: designating a permanent that already has designation d changes nothing at all
  (701.60d a suspected permanent can't become suspected again; 701.64a harness = "if it isn't
  harnessed, it becomes harnessed": harnessing a harnessed permanent does nothing).
* `desig_gets`: a permanent without d gets d, and only that permanent changes.
-/
namespace CR.KwR110c
open CR CR.Gm CR.GameValid

theorem desig_already (g : Game) (t : Nat) (d : SB.Desig)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.zone = .battlefield → d ∈ o.p.des) :
    (EffI.desig t d true).run g = g := by
  simp only [EffI.run, onObj]
  have hm : (g.objs.map fun o => if o.p.id == t && o.zone == .battlefield then { o with p := desF d true o.p } else o) = g.objs := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro o ho; show _ = o
    by_cases c : (o.p.id == t && o.zone == .battlefield) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at c
      have hd := h o ho c.1 c.2
      rw [if_pos (by simp [c.1, c.2])]; simp [desF, hd]
    · rw [if_neg c]
  rw [hm]

/-- a permanent without d gets d; every other object is unchanged -/
theorem desig_gets (g : Game) (t : Nat) (d : SB.Desig) (o : GO) (ho : o ∈ g.objs) (hid : o.p.id = t)
    (hz : o.zone = .battlefield) (hn : d ∉ o.p.des) :
    { o with p := { o.p with des := d :: o.p.des } } ∈ ((EffI.desig t d true).run g).objs ∧
    ∀ x ∈ g.objs, (x.p.id ≠ t ∨ x.zone ≠ .battlefield) → x ∈ ((EffI.desig t d true).run g).objs := by
  simp only [EffI.run, onObj]
  refine ⟨List.mem_map.mpr ⟨o, ho, ?_⟩, fun x hx hne => List.mem_map.mpr ⟨x, hx, ?_⟩⟩
  · have : (o.p.des.contains d) = false := by simpa using hn
    simp [hid, hz, desF, hn]
  · rcases hne with h | h <;> simp [h]
end CR.KwR110c
