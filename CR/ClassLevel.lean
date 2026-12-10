/-!
# 107.16 class level bars, 717 Class cards

107.16a "[Cost]: Level N — [Abilities]" means "[Cost]: This Class's level becomes N. Activate only if
this Class is level N-1 and only as a sorcery" and "As long as this Class is level N or greater, it
has [abilities]". Standalone on the level number (717.2d: no level reads as 1; 717.2a = 107.16a); `act N` is
the level bar's activated ability, `sorc` whether sorcery timing holds now.
-/
namespace CR.ClassLevel

/-- 107.16a: activating the level-N bar: legal only at level N-1 with sorcery timing -/
def act (sorc : Bool) (lvl N : Nat) : Option Nat :=
  if sorc && lvl + 1 == N then some N else none

/-- 107.16a static part: the level-N abilities are on iff the level is N or greater -/
def has (lvl N : Nat) : Bool := decide (N ≤ lvl)

/-- 107.16a: only as a sorcery -/
theorem needs_sorcery (lvl N : Nat) : act false lvl N = none := by simp [act]

/-- 107.16a: only from level N-1: levels are never skipped -/
theorem no_skip (sorc : Bool) (lvl N : Nat) (h : lvl + 1 ≠ N) : act sorc lvl N = none := by
  simp [act, h]

/-- an activation raises the level by exactly one -/
theorem up_one (sorc : Bool) (lvl N l' : Nat) (h : act sorc lvl N = some l') : l' = lvl + 1 := by
  unfold act at h; split at h
  · rename_i hc; simp at hc h; omega
  · cases h

/-- a bar can't be activated again once its level is reached (the Class is no longer at N-1) -/
theorem once (sorc : Bool) (lvl N : Nat) (h : N ≤ lvl) : act sorc lvl N = none := by
  simp [act]; omega

/-- abilities stay: reaching a higher level keeps every lower level's abilities -/
theorem keeps_lower (lvl lvl' N : Nat) (h : lvl ≤ lvl') (hn : has lvl N = true) : has lvl' N = true := by
  simp [has] at *; omega

/-- run a list of level-bar activations (each with its timing); illegal ones do nothing -/
def run : Nat → List (Bool × Nat) → Nat
  | l, [] => l
  | l, (s, N) :: as => run ((act s l N).getD l) as

/-- the level only goes up, one step per legal activation: after k activations it is at most start + k -/
theorem run_le (l : Nat) (as : List (Bool × Nat)) : run l as ≤ l + as.length := by
  induction as generalizing l with
  | nil => simp [run]
  | cons a as ih =>
    obtain ⟨s, N⟩ := a; simp only [run, List.length_cons]
    have := ih ((act s l N).getD l)
    cases e : act s l N with
    | none => simp [e] at this ⊢; omega
    | some l' => have := up_one s l N l' e; simp [e] at *; omega

theorem run_mono (l : Nat) (as : List (Bool × Nat)) : l ≤ run l as := by
  induction as generalizing l with
  | nil => simp [run]
  | cons a as ih =>
    obtain ⟨s, N⟩ := a; simp only [run]
    cases e : act s l N with
    | none => simpa [e] using ih l
    | some l' => have := up_one s l N l' e; have := ih l'; simp [e]; omega

end CR.ClassLevel
