import CR.GameValidP3
/-!
# 117.1, 117.2, 117.2a on the loop's moves and trigger window (R34)

* 117.1: only the player with priority casts spells or activates abilities: a cast or activation
  input of any other player leaves the whole loop state unchanged, cost parts included (the
  exception "unless a spell or ability is instructing a player" is the free-cast permission of a
  resolving effect, `freeFor`).
* 117.2/117.2a: triggered abilities trigger at any time but nothing happens when they trigger: an
  SBA round of the window only adds them to the waiting list, never to the stack, and keeps the
  abilities already waiting.
-/
namespace CR.PriorityActions
open CR CR.Gm CR.GameValid

/-- THEOREM (117.1): a player without priority who has no permission from a resolving effect casts nothing:
the loop's cast input changes nothing (no cost part is paid either) -/
theorem cast_input_needs_priority (R : Rules) (c : CS) (pl i : Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false)
    (hf : freeFor c.ps.s.g pl i = false) : (Move.cast pl i).apply R c = c := by
  rw [Move.apply_cast]; split
  · rfl
  · rw [cast_needs_priority _ _ _ c pl i h hf]; simp [xsCast]

/-- THEOREM (117.1): a player without priority activates nothing: the loop's activation input changes nothing -/
theorem act_input_needs_priority (R : Rules) (c : CS) (pl src k : Nat) (cs : List Nat) (h : seatAllowed c.ps.s.g c.ps.holder pl = false) :
    (Move.act pl src k cs).apply R c = c :=
  act_priority _ _ c pl src k cs h

/-- THEOREM (117.2a): an SBA round never puts anything on the stack (nothing happens when an ability triggers) -/
theorem trigger_no_stack (abil : GO → List GPat) (s : WG) : (wstep abil s).stack = s.stack := by
  unfold wstep; split <;> rfl

/-- THEOREM (117.2a): what an SBA round triggers only waits; the abilities already waiting stay waiting, in order -/
theorem trigger_waits (abil : GO → List GPat) (s : WG) : ∃ l, (wstep abil s).pend = s.pend ++ l := by
  unfold wstep; split
  · exact ⟨_, rfl⟩
  · exact ⟨[], (List.append_nil _).symm⟩

end CR.PriorityActions
