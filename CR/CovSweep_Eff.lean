import CR.GameValidP3
/-!
# Sweep: effects of the machine's effect language stated for single rules (301.7)
-/
namespace CR.CovSweep_Eff
open CR CR.Gm CR.GameValid

/-- THEOREM (301.7, 702.122a): a Vehicle (an artifact) that becomes a creature by its crew ability (the
machine's EffI.animate) is an artifact creature: it is a creature afterwards, its card types (artifact
and any other) are unchanged, and the layer-4 entry it gets only adds the creature type ("is also", not
"becomes": no type is set or removed, until end of turn) -/
theorem crewed_artifact_creature (g : Game) (t : Nat)
    (present : phasedEffectTarget g t = false) :
    (∀ x ∈ ((EffI.animate t).run g).objs, x.p.id = t → x.zone = .battlefield → x.p.creatureOrBattle = true) ∧
    (∀ x ∈ ((EffI.animate t).run g).objs, ∃ y ∈ g.objs, x.p.ctype = y.p.ctype ∧ x.p.id = y.p.id) ∧
    (∃ f, ((EffI.animate t).run g).teffs = g.teffs ++ [(t, false, 0, true, [], true, f)]) := by
  refine ⟨fun x hx hi hz => ?_, fun x hx => ?_, ⟨fun _ => false, by simp [EffI.run, present]⟩⟩
  · simp only [EffI.run, onObj, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    by_cases hc : (y.p.id == t && y.zone == Zone.battlefield) = true
    · simp only [hc, ite_true]; unfold animF; by_cases hb : y.p.creatureOrBattle = true <;> simp [hb]
    · simp only [hc, Bool.false_eq_true, ite_false] at hi hz; simp_all
  · simp only [EffI.run, onObj, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, hy, ?_⟩
    split
    · unfold animF; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

end CR.CovSweep_Eff
