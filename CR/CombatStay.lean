import CR.GameValidAll
/-!
# 506.4a/b: what does NOT remove a creature from combat
506.4b: tapping or untapping an attacker/blocker doesn't remove it from combat. 506.4a: effects
that would have stopped it attacking/blocking (the declaration gates) are only checked at
declaration; combat membership afterwards reads only battlefield presence and creature-ness.
-/
namespace CR.CombatStay
open CR CR.Gm CR.GameValidStack

theorem onBfId_tap (g : Game) (t : Nat) (on : Bool) (i : Nat) :
    onBfId (setTap g t on) i = onBfId g i := by
  unfold setTap; split
  · rfl
  · split
    · rfl
    · simp only [onBfId, onObj, List.any_map]
      congr 1; funext o; simp only [Function.comp]; split <;> rfl

/-- THEOREM (506.4b): after a tap/untap, the combat prune keeps exactly the same attackers and
blockers -/
theorem tap_keeps_combat (s : CC) (t : Nat) (on : Bool) :
    (prune { s with c := setGame (setTap s.c.ps.s.g t on) s.c }).atk = (prune s).atk ∧
    (prune { s with c := setGame (setTap s.c.ps.s.g t on) s.c }).blk = (prune s).blk := by
  have e : onBfId (setTap s.c.ps.s.g t on) = onBfId s.c.ps.s.g := funext (onBfId_tap _ t on)
  simp only [prune, setGame, e]; trivial

end CR.CombatStay
