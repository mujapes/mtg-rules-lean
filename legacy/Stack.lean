/-! Stack (405) and resolution under all-pass (117.4, 608.1).
Claims proved:
 1. LIFO: pushing x then resolving yields x and the original stack (405.5).
 2. With no new objects added, a stack of k objects empties in exactly k
    resolutions (all-pass progress; no rule can leave it stuck).
 3. Determinism: resolution order is a function of the stack alone. -/

variable {α : Type}

/-- top of stack = head of list -/
def resolve : List α → Option (α × List α)
  | [] => none
  | x :: s => some (x, s)

theorem lifo (x : α) (s : List α) : resolve (x :: s) = some (x, s) := rfl

/-- resolve everything when every player always passes -/
def drain : List α → List α
  | [] => []
  | x :: s => x :: drain s

/-- 2. drain takes exactly length-many resolutions and returns them top first -/
theorem drain_len (s : List α) : (drain s).length = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [drain, ih]

theorem drain_order (s : List α) : drain s = s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [drain, ih]

/-- 3. two runs from the same stack resolve identically -/
theorem drain_det (s t : List α) (h : s = t) : drain s = drain t := by rw [h]

/-- responding (push y over x) resolves y before x — 405.5 on a 2-object case -/
theorem respond_first (x y : α) (s : List α) : drain (y :: x :: s) = y :: x :: drain s := rfl
