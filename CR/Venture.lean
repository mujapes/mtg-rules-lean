/-!
# 701.49 venture into the dungeon / 309 dungeons
Dungeon = rooms 0..n with exits (arrows). Bottommost room = no exits. State = current
(dungeon, room) or none, plus completed count (309.7).
* 49a none => choose a dungeon, marker on room 0 (topmost)
* 49b not bottom => move along a chosen arrow
* 49c bottom => complete it (remove), then start a chosen dungeon at room 0
-/
namespace CR.Dng

structure Dungeon where
  exits : Nat → List Nat

structure St where
  cur : Option (Nat × Nat)      -- (dungeon id, room)
  completed : Nat := 0

/-- `pick` = chosen dungeon if a new one is needed, `nxt` = chosen exit -/
def venture (ds : Nat → Dungeon) (pick nxt : Nat) (s : St) : St :=
  match s.cur with
  | none => { s with cur := some (pick, 0) }
  | some (d, r) =>
    if (ds d).exits r = [] then { cur := some (pick, 0), completed := s.completed + 1 }
    else if nxt ∈ (ds d).exits r then { s with cur := some (d, nxt) } else s

def ventureOK (ds : Nat → Dungeon) (nxt : Nat) (s : St) : Bool :=
  match s.cur with
  | some (d, r) => (ds d).exits r = [] || ((ds d).exits r).contains nxt
  | none => true

theorem start_top (ds : Nat → Dungeon) (p n : Nat) (s : St) (h : s.cur = none) : (venture ds p n s).cur = some (p, 0) := by
  simp [venture, h]

/-- moves only along an arrow -/
theorem follows_arrow (ds : Nat → Dungeon) (p n d r : Nat) (s : St) (h : s.cur = some (d, r))
    (hx : (ds d).exits r ≠ []) (ok : ventureOK ds n s = true) :
    (venture ds p n s).cur = some (d, n) ∧ n ∈ (ds d).exits r := by
  have edge : n ∈ (ds d).exits r := by simpa [ventureOK, h, hx] using ok
  simp [venture, h, hx, edge]

theorem bottom_completes (ds : Nat → Dungeon) (p n d r : Nat) (s : St) (h : s.cur = some (d, r))
    (hx : (ds d).exits r = []) : (venture ds p n s).completed = s.completed + 1 ∧ (venture ds p n s).cur = some (p, 0) := by
  simp [venture, h, hx]

/-- completed never decreases -/
theorem completed_mono (ds : Nat → Dungeon) (p n : Nat) (s : St) : s.completed ≤ (venture ds p n s).completed := by
  unfold venture; split
  · simp
  · split
    · simp
    · split <;> simp
end CR.Dng
