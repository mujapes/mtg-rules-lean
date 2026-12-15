import CR.MultiR102
import CR.DungeonLoop
/-!
# R112: 801.2a/b (range of influence) and 309.4c (venture) on the machine (a LEAF)

`MultiR102.inR` is the loop's range-of-influence check (the multiplayer gate `mgate` refuses moves
out of range); `DungeonLoop.ventureE` is the loop's venture effect.
-/
namespace CR.MiscM
open CR CR.Gm CR.GameValid CR.MultiR102 CR.DungeonLoop CR.Dng

/-- THEOREM (801.2b): every player is within their own range of influence -/
theorem self_in_range (M : MP) (n : Nat) (g : Game) (a : Nat) : inR M n g a a = true := by
  unfold inR; split
  · rfl
  · exact CR.self_in_range _ _ a

/-- THEOREM (801.2a): with range of influence 1, a neighbouring seat in the turn’s range snapshot is in range -/
theorem neighbour_in_range (M : MP) (n : Nat) (g : Game) (a b : Nat) (hr : M.rng a = some 1)
    (h : seat (CR.GameValidStack.combatRangeRing n g) b = seat (CR.GameValidStack.combatRangeRing n g) a + 1) : inR M n g a b = true := by
  simp only [inR, hr]; exact CR.neighbour_in_range _ a b h

/-- THEOREM (309.4c): a venture always leaves the player's venture marker in a room of a dungeon
(so that room's ability triggers) -/
theorem venture_in_room (ds pl pick nxt) (g : Game)
    (ok : ∀ d r, (stOf g pl).cur = some (d, r) → (ds d).exits r ≠ [] → ventureOK ds nxt (stOf g pl) = true) :
    ∃ d r, (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (d, r) := by
  cases h : (stOf g pl).cur with
  | none => exact ⟨pick, 0, run_start ds pl pick nxt g h⟩
  | some dr =>
    obtain ⟨d, r⟩ := dr
    by_cases hx : (ds d).exits r = []
    · exact ⟨pick, 0, (run_bottom ds pl pick nxt g d r h hx).2⟩
    · exact ⟨d, nxt, (run_arrow ds pl pick nxt g d r h hx (ok d r h hx)).1⟩

end CR.MiscM
