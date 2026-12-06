/-!
# 500.8-500.10, 500.12, 501.1, 503.2, 506.6, 508.6 — extra phases/steps, "alone", attacking vs attacked
* 500.8/9 an extra phase/step is inserted DIRECTLY after the named one; so several created after the
  same one run most-recent-first (insertion = push at that point)
* 500.12 no events between steps: the schedule is a plain list, nothing lives between entries
* 503.2 "after upkeep" with several upkeeps = after the FIRST upkeep ends
* 506.6 attacks a player alone = the only creature declared attacking that player
* 508.6 "attacking" (now, controls an attacking creature) vs "attacked" (declared this combat)
-/
namespace CR.ExtraPhases

/-- schedule of the rest of the turn; insert `x` directly after the first occurrence of `after` -/
def insertAfter {α} [DecidableEq α] (after x : α) : List α → List α
  | [] => []
  | y :: ys => if y = after then y :: x :: ys else y :: insertAfter after x ys

theorem most_recent_first {α} [DecidableEq α] (a x y : α) (rest : List α) :
    insertAfter a y (insertAfter a x (a :: rest)) = a :: y :: x :: rest := by
  simp [insertAfter]

theorem insert_len {α} [DecidableEq α] (a x : α) (l : List α) (h : a ∈ l) :
    (insertAfter a x l).length = l.length + 1 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : y = a
    · simp [insertAfter, hy]
    · have : a ∈ ys := by simp_all [eq_comm]
      simp [insertAfter, hy, ih this]

-- 503.2: index of the first upkeep that has ended
def afterUpkeepOK (upkeepsEnded : Nat) : Bool := upkeepsEnded ≥ 1

-- 506.6: declarations (creature, player)
def alone (decl : List (Nat × Nat)) (c p : Nat) : Bool :=
  decl.contains (c, p) && (decl.filter (·.2 == p)).length == 1
theorem alone_single (c p : Nat) : alone [(c, p)] c p = true := by simp [alone]
theorem not_alone_two (c d p : Nat) : alone [(c, p), (d, p)] c p = false := by simp [alone]

-- 508.6
def attacked (declared : List (Nat × Nat)) (ctrl : Nat → Nat) (a b : Nat) : Bool :=
  declared.any fun (c, p) => ctrl c == a && p == b
def attacking (nowAttacking : List (Nat × Nat)) (ctrl : Nat → Nat) (a b : Nat) : Bool :=
  nowAttacking.any fun (c, p) => ctrl c == a && p == b
/-- a removed attacker: still "attacked", no longer "attacking" -/
theorem attacked_persists (decl : List (Nat × Nat)) (ctrl : Nat → Nat) (a b : Nat)
    (h : attacked decl ctrl a b = true) : attacking [] ctrl a b = false ∧ attacked decl ctrl a b = true := by
  simp [attacking, h]

end CR.ExtraPhases
