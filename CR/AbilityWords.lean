import CR.GameValidStackP3
/-!
# 113.3b, 113.7a, 113.8, 113.9: abilities on the loop's stack (R18)

Stack entries of the loop (WG.stack) are keys (object id, k): k = 0 a spell (GameValidStackP1.isSpell),
k = 2j+1 the j-th activated ability of the source (GameActivate.activate), other k triggered abilities.
* 113.3b/602.2: activating puts exactly the entry (src, 2k+1) on the stack, only for the player with
  priority who controls the source (113.8: so the activator is the ability's controller).
* 113.7a: once on the stack an ability is independent of its source: removing the source from the board
  (any Game change) leaves the stack entry where it is.
* 113.9: abilities aren't spells: countering a spell (701.6, counterWG) or a spell leaving the stack never
  removes an ability entry.
-/
namespace CR.AbilityWords
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- an activated ability's key is never a spell key -/
theorem act_not_spell (src k : Nat) : isSpell (src, 2 * k + 1) = false := by
  simp [isSpell]

/-- 113.9: a spell leaving the stack (resolved, countered) keeps every ability entry, in order -/
theorem leave_keeps_abilities (s : WG) (t : Nat) (z : Zone) :
    (leaveStack s t z).stack.filter (fun y => !isSpell y) = s.stack.filter (fun y => !isSpell y) := by
  unfold leaveStack leaveRaw lsS; dsimp only
  rw [List.filter_filter]; congr 1; funext y
  cases h : isSpell y <;> simp [h]

/-- 113.9: "counter target spell" never counters an ability -/
theorem counter_keeps_ability (s : WG) (t : Nat) (y : Nat × Nat) (hy : y ∈ s.stack) (ha : isSpell y = false) :
    y ∈ (counterWG s t).stack := by
  unfold counterWG leaveStack leaveRaw lsS
  split
  · exact hy
  · split <;> simp [hy, ha]

/-- 113.7a: the stack does not depend on the board: whatever happens to the source on the board
(destroyed, exiled, ...), the ability's entry stays -/
theorem independent_of_source (s : WG) (g' : Game) : ({ s with g := g' } : WG).stack = s.stack := rfl

/-- 113.8 + 602.2: an activation that does anything was made by the player with priority who controls
the source on the battlefield, or (R30, 113.6m) holds the card in their hand, or (W2c, 113.6b) owns it in their graveyard (the ability's controller is that player) -/
theorem act_controller_is_activator (abil m) (c : CS) (pl src k : Nat) (cs : List Nat)
    (h : activate abil m c pl src k cs ≠ c) :
    seatAllowed c.ps.s.g c.ps.holder pl = true ∧ ((∃ o, findBf c.ps.s.g src = some o ∧ o.p.ctrl = pl) ∨
      (findBf c.ps.s.g src = none ∧ ∃ o, findHG c.ps.s.g pl src = some o)) := by
  unfold activate actBf at h
  by_cases hh : seatAllowed c.ps.s.g c.ps.holder pl = true
  · refine ⟨hh, ?_⟩
    rw [if_neg (by simp [hh])] at h
    cases hf : findBf c.ps.s.g src with
    | none =>
      refine .inr ⟨rfl, ?_⟩
      rw [hf] at h; simp only at h
      unfold handAct at h
      cases hh2 : findHG c.ps.s.g pl src with
      | none => rw [hh2] at h; exact absurd rfl h
      | some o => exact ⟨o, rfl⟩
    | some o =>
      refine .inl ⟨o, rfl, ?_⟩
      rw [hf] at h; simp only at h
      by_cases hc : o.p.ctrl = pl
      · exact hc
      · rw [if_pos hc] at h; exact absurd rfl h
  · rw [if_pos (by simpa using hh)] at h; exact absurd rfl h

/-- 113.3b: an activation either changes nothing or puts exactly its own key on top -/
theorem act_puts_key (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    activate abil m c pl src k cs = c ∨ (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack :=
  act_one abil m c pl src k cs

end CR.AbilityWords
