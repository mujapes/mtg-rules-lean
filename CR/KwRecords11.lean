/-!
# GAP 213 (702.105a): dethrone: defending player of THAT attacker has the most life or is tied.
# GAP 214 (702.106 hidden info): engine holds secrets; another player's view never contains them.
# GAP 216 (702.111b, 509.1c): menace is a whole-declaration constraint: 0 or ≥2 blockers.
(212, 215 = per-object records, as 161 kicker.)
-/
namespace CR.KwRecords11

-- 213
def dethrone (lives : List Nat) (defLife : Nat) : Bool := lives.all (· ≤ defLife)
theorem dethrone_tie (l : Nat) : dethrone [l, l] l = true := by simp [dethrone]
theorem dethrone_not_top (a d : Nat) (h : d < a) : dethrone [a] d = false := by simp [dethrone]; omega

-- 214: secrets keyed by owner; view for player p filters others'
def view (secrets : List (Nat × String)) (p : Nat) : List (Nat × String) := secrets.filter (·.1 == p)
theorem view_private (s : List (Nat × String)) (p : Nat) : ∀ x ∈ view s p, x.1 = p := by
  intro x hx; simp [view] at hx; exact hx.2

-- 216: block declaration = list of (blocker, attacker)
def countOn (decl : List (Nat × Nat)) (a : Nat) : Nat := (decl.filter (·.2 == a)).length
def menaceOK (decl : List (Nat × Nat)) (a : Nat) : Bool := countOn decl a ≠ 1
theorem menace_single_illegal (b a : Nat) : menaceOK [(b, a)] a = false := by simp [menaceOK, countOn]
theorem menace_unblocked_ok (a : Nat) : menaceOK [] a = true := by simp [menaceOK, countOn]
theorem menace_two_ok (b c a : Nat) : menaceOK [(b, a), (c, a)] a = true := by simp [menaceOK, countOn]

end CR.KwRecords11
