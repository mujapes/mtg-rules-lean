/-!
# 702.32 fading vs 702.63 vanishing: same countdown, different death moment
* fading N: upkeep remove one; if you CAN'T (0 counters), sacrifice => lives N+1 upkeeps' worth:
  sacrificed on upkeep N+1
* vanishing N: upkeep remove one if any; when the LAST is removed, sacrifice => sacrificed on upkeep N
  (vanishing 0 / no counters: never removes, never sacrificed by itself)
-/
namespace CR.Fade

structure S where
  c : Nat
  onBf : Bool := true

def fadeUp (s : S) : S := if s.c = 0 then { s with onBf := false } else { s with c := s.c - 1 }
def vanUp (s : S) : S := if s.c = 0 then s else if s.c = 1 then { c := 0, onBf := false } else { s with c := s.c - 1 }

def iter (f : S → S) : Nat → S → S
  | 0, s => s
  | k+1, s => iter f k (f s)

theorem fade_alive (n k : Nat) (hk : k ≤ n) : (iter fadeUp k ⟨n, true⟩) = ⟨n - k, true⟩ := by
  induction k generalizing n with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter, fadeUp]
    have : n ≠ 0 := by omega
    simp only [this, if_false]
    rw [ih (n-1) (by omega)]; congr 1; omega

theorem iter_succ' (f : S → S) (k : Nat) : ∀ s, iter f (k+1) s = f (iter f k s) := by
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (f s)

theorem fade_dies (n : Nat) : (iter fadeUp (n+1) ⟨n, true⟩).onBf = false := by
  rw [iter_succ', fade_alive n n (Nat.le_refl n)]; simp [fadeUp]

theorem van_alive (k : Nat) : ∀ a, k < a → iter vanUp k ⟨a, true⟩ = ⟨a - k, true⟩ := by
  induction k with
  | zero => intro a _; rfl
  | succ k ih =>
    intro a h; rw [iter_succ', ih a (by omega)]
    simp only [vanUp]; rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)]; rw [Nat.sub_sub]

theorem van_dies (n : Nat) (h : 1 ≤ n) : (iter vanUp n ⟨n, true⟩).onBf = false := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iter_succ', van_alive m (m+1) (by omega)]
  simp [vanUp]

theorem van_zero_forever (k : Nat) : iter vanUp k ⟨0, true⟩ = ⟨0, true⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iter, vanUp, ih]
end CR.Fade
