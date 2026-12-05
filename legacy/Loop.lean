/-! Loops (HOLES #241/#242): 733.4 "a loop of only mandatory actions is a draw";
"loop" is undefined. Perfected definition: exact repetition of the full state with
only mandatory actions between (733.3 hint).
Proved: (1) with deterministic mandatory steps, one repetition implies the
play cycles forever (so calling it a draw loses nothing);
(2) repetition does not cover all endless mandatory play: an unbounded state
(a counter growing each step) never repeats, so the rules also need a cap or
an explicit "non-repeating endless play" clause. -/

def iter {σ : Type} (f : σ → σ) : Nat → σ → σ
  | 0, s => s
  | n + 1, s => iter f n (f s)

theorem iter_add {σ : Type} (f : σ → σ) (a b : Nat) (s : σ) :
    iter f (a + b) s = iter f b (iter f a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; simp [iter, ih]

/-- 1. if the state after k>0 steps equals the start, it returns every k steps -/
theorem cycles {σ : Type} (f : σ → σ) (s : σ) (k : Nat) (h : iter f k s = s) :
    ∀ m, iter f (m * k) s = s := by
  intro m
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_mul, iter_add, ih, h]

/-- 2. endless non-repeating mandatory play exists in the model -/
theorem no_repeat (n k : Nat) (hk : 0 < k) : iter Nat.succ k n ≠ n := by
  have : ∀ k n, iter Nat.succ k n = n + k := by
    intro k; induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; simp [iter, ih]; omega
  rw [this]; omega
