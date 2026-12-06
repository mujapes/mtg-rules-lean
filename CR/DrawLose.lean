/-!
# GAP 16: 104.3c ("required to draw more than are left") vs 704.5b ("attempted to draw from empty")
Our rule = 704.5b (the SBA). A draw of n = n single draws (121.2); each single draw either takes the
top card or, from an empty library, sets the attempted-flag. A replaced draw (dredge, 614) is not
an attempt. Proven: for plain draws both rules agree; "draw up to N" never loses when the
player chooses k ≤ library size.
-/
namespace CR.DrawLose

/-- (library left, cards drawn, attempted-from-empty flag) -/
def drawN : Nat → Nat → Nat × Nat × Bool
  | lib, 0 => (lib, 0, false)
  | 0, n + 1 => let r := drawN 0 n; (0, r.2.1, true)
  | lib + 1, n + 1 => let r := drawN lib n; (r.1, r.2.1 + 1, r.2.2)

/-- 104.3c and 704.5b agree on plain draws: flag iff asked for more than the library holds -/
theorem agree (lib n : Nat) : (drawN lib n).2.2 = decide (lib < n) := by
  induction n generalizing lib with
  | zero => cases lib <;> simp [drawN]
  | succ n ih => cases lib with
    | zero => simp [drawN]
    | succ l => simp [drawN, ih]

/-- 104.3c "they draw the remaining cards": drawn = min n lib -/
theorem drawn_min (lib n : Nat) : (drawN lib n).2.1 = min n lib := by
  induction n generalizing lib with
  | zero => simp [drawN]
  | succ n ih => cases lib with
    | zero => simp [drawN, ih]
    | succ l => simp [drawN, ih]

/-- "draw up to N": choosing k ≤ library never sets the flag -/
theorem up_to_safe (lib k : Nat) (h : k ≤ lib) : (drawN lib k).2.2 = false := by
  rw [agree]; simp; omega
end CR.DrawLose
