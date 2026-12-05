/-! Combat damage division (510.1a/c, current rules: no damage assignment order) and
trample (702.19b). Proved: (1) for a blocked creature with n ≥ 1 blockers and power p,
a legal division always exists and divisions conserve p; (2) the trample split
"lethal to every blocker, rest to the player" conserves p and gives the player
damage only when every blocker received lethal. -/

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

/-- all damage to the first blocker, 0 to the rest -/
def allFirst (p : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => p :: List.replicate n 0

theorem sum_rep0 (n : Nat) : sum (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, sum, ih]

/-- 1. existence of a legal division for n ≥ 1 blockers -/
theorem division_exists (p n : Nat) (hn : 0 < n) :
    ∃ d : List Nat, d.length = n ∧ sum d = p := by
  refine ⟨allFirst p n, ?_, ?_⟩
  · cases n with
    | zero => omega
    | succ n => simp [allFirst]
  · cases n with
    | zero => omega
    | succ n => simp [allFirst, sum, sum_rep0]

/-- 2. trample: lethal amounts `l`, power p ≥ sum l -/
def trample (p : Nat) (l : List Nat) : List Nat × Nat := (l, p - sum l)

theorem trample_conserves (p : Nat) (l : List Nat) (h : sum l ≤ p) :
    sum (trample p l).1 + (trample p l).2 = p := by
  simp [trample]; omega

theorem trample_player_only_after_lethal (p : Nat) (l : List Nat)
    (h : 0 < (trample p l).2) : sum l < p := by
  simp [trample] at h; omega
