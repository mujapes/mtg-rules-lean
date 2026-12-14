import CR.Venture
/-!
# 309 dungeons: the SBA of 309.6 and room triggers of 309.4c on the standalone venture state (R20)

STANDALONE: the Game has no dungeon objects, venture markers or command-zone room abilities
(GAPS 311 says what is missing). Proved here on CR.Dng.St (Venture.lean):
* 309.3  a player has at most one dungeon in the command zone: St.cur is an Option (by construction)
* 309.4a entering puts the marker on the topmost room (Venture.start_top)
* 309.4c each move of the marker into a room triggers that room's ability (`roomTrig`)
* 309.5a/b moves along an arrow / completes at the bottom (Venture.follows_arrow, bottom_completes)
* 309.6  SBA: marker on the bottommost room and no room ability of it pending -> removed, completed
* 309.7  completing = the removal (counted in `completed`)
-/
namespace CR.Dng

/-- 309.4c: the room the marker just moved into, whose room ability triggers -/
def roomTrig (s t : St) : Option (Nat × Nat) := if t.cur ≠ s.cur then t.cur else none

/-- 309.6: the dungeon state-based action; `pending` = a room ability of the dungeon has triggered
and not left the stack -/
def sba (ds : Nat → Dungeon) (pending : Bool) (s : St) : St :=
  match s.cur with
  | some (d, r) => if (ds d).exits r = [] && !pending then { cur := none, completed := s.completed + 1 } else s
  | none => s

def sbaApplies (ds : Nat → Dungeon) (pending : Bool) (s : St) : Bool :=
  match s.cur with
  | some (d, r) => (ds d).exits r = [] && !pending
  | none => false

/-- 309.6 + 309.7: at the bottom with nothing pending, the dungeon is removed and completed -/
theorem sba_completes (ds : Nat → Dungeon) (s : St) (d r : Nat) (h : s.cur = some (d, r))
    (hb : (ds d).exits r = []) : (sba ds false s).cur = none ∧ (sba ds false s).completed = s.completed + 1 := by
  simp [sba, h, hb]

/-- 309.6: while its last room ability is pending, the dungeon stays -/
theorem sba_waits (ds : Nat → Dungeon) (s : St) : sba ds true s = s := by
  unfold sba; split
  · simp
  · rfl

/-- 309.6: not at the bottom, nothing happens -/
theorem sba_not_bottom (ds : Nat → Dungeon) (p : Bool) (s : St) (d r : Nat) (h : s.cur = some (d, r))
    (hb : (ds d).exits r ≠ []) : sba ds p s = s := by
  simp [sba, h, hb]

/-- 704.3: after the SBA it no longer applies -/
theorem sba_stable (ds : Nat → Dungeon) (p : Bool) (s : St) : sbaApplies ds p (sba ds p s) = false := by
  unfold sba; split
  · rename_i d r h
    split
    · simp [sbaApplies]
    · rename_i hn; simp only [sbaApplies, h]; simpa using hn
  · rename_i h; simp [sbaApplies, h]

/-- 309.4c: a venture always moves the marker into a room, so a room ability triggers -/
theorem venture_triggers (ds : Nat → Dungeon) (p n : Nat) (s : St) (ok : ventureOK ds n s = true)
    (hne : ∀ d r, s.cur = some (d, r) → (ds d).exits r ≠ [] → n ≠ r)
    (hb : ∀ d r, s.cur = some (d, r) → (ds d).exits r = [] → (p, 0) ≠ (d, r)) :
    roomTrig s (venture ds p n s) = (venture ds p n s).cur := by
  unfold roomTrig; split
  · rfl
  · rename_i heq; exfalso
    unfold venture at heq; split at heq
    · rename_i hc; rw [hc] at heq; simp at heq
    · rename_i d r hc
      split at heq
      · rename_i hx; rw [hc] at heq; simp at heq; exact hb d r hc hx (by rw [heq.1, heq.2])
      · rename_i hx
        have edge : n ∈ (ds d).exits r := by simpa [ventureOK, hc, hx] using ok
        simp [edge, hc] at heq
        exact hne d r hc hx heq

end CR.Dng
