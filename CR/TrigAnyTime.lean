import CR.GameValidP3
/-!
# 603.2a, 605.5b on the loop (R34)

* 603.2a: triggered abilities aren't cast or activated, so they trigger even when it isn't legal to
  cast spells or activate abilities. On the loop, what an SBA round triggers does not depend on the
  stack (sorcery timing, 307.1) or on anything about priority: the same round on the same board with
  any other stack collects exactly the same abilities.
* 605.5b: a spell can never be a mana ability: a cast input that does anything puts the new spell on
  the stack (the resolving mana abilities `.mana` never use the stack, 605.3b); the stack below is kept.
-/
namespace CR.TrigAnyTime
open CR CR.Gm CR.GameValid

/-- THEOREM (603.2a): an SBA round triggers the same abilities whatever is on the stack -/
theorem trig_indep_stack (abil : GO → List GPat) (s : WG) (st : List (Nat × Nat)) :
    (wstep abil { s with stack := st }).pend = (wstep abil s).pend ∧
    (wstep abil { s with stack := st }).g = (wstep abil s).g := by
  unfold wstep; split <;> exact ⟨rfl, rfl⟩

/-- THEOREM (605.5b, 601.2a): a cast input either changes nothing or puts the new spell (id = the
game's next id) on top of the stack, keeping the stack below -/
theorem cast_on_stack (R : Rules) (c : CS) (pl i : Nat) :
    (Move.cast pl i).apply R c = c ∨
      ((Move.cast pl i).apply R c).ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack := by
  rw [Move.apply_cast]; split
  · exact .inl rfl
  · have e : ∀ d, (xsCast R pl c d).ps.s.stack = d.ps.s.stack := fun d =>
      xsCast_cases (fun x => x.ps.s.stack = d.ps.s.stack) R pl c d rfl (fun _ _ _ => rfl)
    by_cases h : Gm.cast R.cost R.sorc R.main c pl i = c
    · left; rw [h]; unfold xsCast; simp
    · right; rw [e]; revert h; unfold Gm.cast
      repeat' split
      all_goals first | (intro h; exact absurd rfl h) | (intro _; rfl)

end CR.TrigAnyTime
