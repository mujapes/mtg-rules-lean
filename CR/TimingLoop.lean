import CR.GameValidP3
/-!
# 117.1a/117.1b/117.3c/117.7 on the loop's own cast and activate (R18)

GamePass proves 117.3b/117.3d/117.4 on gpass and 117.3c on the abstract `gact`; here the same rules on the
loop's real moves (GameCast.cast, GameActivate.activate):
* 117.1a: only the player with priority casts (unless the card says it may be cast without it, freeFor);
  a sorcery-speed card needs a main phase of its controller's turn and an empty stack.
* 117.1b: an activated ability without timing restriction passes the timing check at any time.
* 117.3c: after casting or activating, the same player holds priority and the pass count restarts.
* 117.7: the new spell/ability goes on top of what was there: it is "in response to" each earlier one.
-/
namespace CR.TimingLoop
open CR CR.Gm CR.GameValid

/-- 117.1b: no timing restriction: the timing check always passes -/
theorem instant_speed (m own empty : Bool) : mayCast false m own empty = true := rfl

/-- 117.1a: sorcery speed = main phase, own turn, empty stack -/
theorem sorcery_speed (m own empty : Bool) : mayCast true m own empty = (m && own && empty) := by simp [mayCast]

/-- 117.3c + 117.7 for activation: nothing happened, or the same player keeps priority, passes restart,
and the ability is on top of the old stack -/
theorem act_keeps_priority (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    activate abil m c pl src k cs = c ∨
      ((activate abil m c pl src k cs).ps.holder = c.ps.holder ∧ (activate abil m c pl src k cs).ps.passes = 0 ∧
       (activate abil m c pl src k cs).ps.s.stack = (src, 2 * k + 1) :: c.ps.s.stack) := by
  unfold activate actBf
  split
  · exact Or.inl rfl
  · split
    · rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- 117.1a: without priority (and with no permission to cast without it) casting does nothing -/
theorem cast_needs_priority (cost sorc m) (c : CS) (pl i : Nat) (hh : c.ps.holder ≠ pl)
    (hf : freeFor c.ps.s.g pl i = false) : Gm.cast cost sorc m c pl i = c := by
  unfold Gm.cast; rw [if_pos ⟨hh, hf⟩]

/-- 117.1a: a sorcery-speed card outside its timing (and not free to cast) is refused -/
theorem cast_sorcery_timing (cost sorc m) (c : CS) (pl i : Nat) (o : GO) (ho : findCast c.ps.s.g pl i = some o)
    (hf : freeFor c.ps.s.g pl i = false)
    (ht : mayCast (sorc o.p.name) m (pl == c.ps.active) c.ps.s.stack.isEmpty = false) : Gm.cast cost sorc m c pl i = c := by
  unfold Gm.cast; by_cases hh : c.ps.holder = pl
  · rw [if_neg (by simp [hh])]; rw [ho]; simp only; rw [if_pos ⟨hf, ht⟩]
  · rw [if_pos ⟨hh, hf⟩]

/-- 117.3c + 117.7 for casting: nothing happened, or the same player keeps priority, passes restart, and
the spell is on top of the old stack -/
theorem cast_keeps_priority (cost sorc m) (c : CS) (pl i : Nat) :
    Gm.cast cost sorc m c pl i = c ∨
      ((Gm.cast cost sorc m c pl i).ps.holder = c.ps.holder ∧ (Gm.cast cost sorc m c pl i).ps.passes = 0 ∧
       (Gm.cast cost sorc m c pl i).ps.s.stack = (c.ps.s.g.fresh, 0) :: c.ps.s.stack) := by
  unfold Gm.cast
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- 117.7: whatever was on the stack before a cast or activation is still underneath, unchanged -/
theorem in_response (abil m) (c : CS) (pl src k : Nat) (cs : List Nat) :
    ∃ top : List (Nat × Nat), (activate abil m c pl src k cs).ps.s.stack = top ++ c.ps.s.stack := by
  rcases act_keeps_priority abil m c pl src k cs with h | ⟨_, _, h⟩
  · exact ⟨[], by rw [h]; rfl⟩
  · exact ⟨[(src, 2 * k + 1)], by rw [h]; rfl⟩

end CR.TimingLoop
