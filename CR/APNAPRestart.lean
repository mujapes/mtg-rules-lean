/-!
# GAP 15: 101.4d APNAP restarts terminate when the choices that can still be created are finite
Each made choice may create k new choices (for anyone, causing a restart); k is drawn from a
budget B (choices the objects involved can still demand). pending + budget falls by one per choice,
so at most pending + B choices are made. An unbounded budget = a mandatory loop -> LoopDraw.
-/
namespace CR.APNAP

structure St where
  pending : Nat
  budget : Nat

/-- make one choice that creates k new outstanding choices (restart if any earlier player gets one) -/
def choose (s : St) (k : Nat) : St :=
  { pending := s.pending - 1 + min k s.budget, budget := s.budget - min k s.budget }

theorem measure_drops (s : St) (k : Nat) (h : 0 < s.pending) :
    (choose s k).pending + (choose s k).budget < s.pending + s.budget := by
  simp [choose]; omega

/-- run with any sequence of created counts: done (pending = 0) within pending + budget choices -/
def runC : St → List Nat → St
  | s, [] => s
  | s, k :: ks => if s.pending = 0 then s else runC (choose s k) ks

theorem finishes (s : St) (ks : List Nat) (h : s.pending + s.budget ≤ ks.length) : (runC s ks).pending = 0 := by
  induction ks generalizing s with
  | nil => simp at h; simp [runC]; omega
  | cons k ks ih =>
    simp only [runC]; split
    · assumption
    · apply ih; have := measure_drops s k (by omega); simp at h; omega
end CR.APNAP
