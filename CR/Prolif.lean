/-!
# 701.34 proliferate
701.34a: choose any number of permanents and/or players that have a counter; give each one
additional counter of EACH kind already there. Counters = `c x k` (object/player x, kind k).
-/
namespace CR.Prolif

def prolif (c : Nat → Nat → Nat) (chosen : Nat → Bool) : Nat → Nat → Nat :=
  fun x k => if chosen x && c x k != 0 then c x k + 1 else c x k

/-- never adds a kind that was not there -/
theorem no_new_kind (c : Nat → Nat → Nat) (ch : Nat → Bool) (x k : Nat) (h : c x k = 0) : prolif c ch x k = 0 := by
  simp [prolif, h]

/-- each chosen kind already present goes up by exactly one -/
theorem plus_one (c : Nat → Nat → Nat) (ch : Nat → Bool) (x k : Nat) (hx : ch x = true) (h : c x k ≠ 0) :
    prolif c ch x k = c x k + 1 := by
  simp [prolif, hx, h]

/-- unchosen objects/players are untouched -/
theorem unchosen (c : Nat → Nat → Nat) (ch : Nat → Bool) (x k : Nat) (hx : ch x = false) : prolif c ch x k = c x k := by
  simp [prolif, hx]

/-- choosing nothing does nothing -/
theorem none_id (c : Nat → Nat → Nat) : prolif c (fun _ => false) = c := by
  funext x k; simp [prolif]

/-- counters never decrease -/
theorem mono (c : Nat → Nat → Nat) (ch : Nat → Bool) (x k : Nat) : c x k ≤ prolif c ch x k := by
  simp only [prolif]; split <;> omega
end CR.Prolif
