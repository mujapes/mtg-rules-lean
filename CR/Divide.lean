/-!
# 601.2d: dividing an effect among targets
If a spell or ability divides or distributes an effect (damage, counters) among targets, the player
announces the division while casting. Each target must receive at least one (601.2d); the parts
add up to the amount. 608.2b: on resolution, illegal targets get nothing and the parts given to
legal targets do not change.
-/
namespace Divide

/-- 601.2d: a legal division of amount `amt` over `n` targets -/
def divOK (amt n : Nat) (d : List Nat) : Bool :=
  d.length == n && d.all (fun k => decide (1 ≤ k)) && d.sum == amt

/-- 608.2b: what legal targets receive on resolution: the announced part, or 0 if now illegal -/
def dealt (d : List Nat) (legal : List Bool) : List Nat :=
  (d.zip legal).map (fun p => if p.2 then p.1 else 0)

theorem div_needs_amount (amt n : Nat) (d : List Nat) (h : divOK amt n d = true) : n ≤ amt := by
  simp only [divOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hp⟩, hs⟩ := h
  subst hl; subst hs
  induction d with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hp a (by simp)
    have := ih (fun x hx => hp x (by simp [hx]))
    omega

/-- 601.2d: more targets than the amount can't be chosen -/
theorem too_many_targets (amt n : Nat) (d : List Nat) (h : amt < n) : divOK amt n d = false := by
  cases hd : divOK amt n d
  · rfl
  · have := div_needs_amount amt n d hd; omega

theorem dealt_le (d : List Nat) (legal : List Bool) : (dealt d legal).sum ≤ d.sum := by
  induction d generalizing legal with
  | nil => simp [dealt]
  | cons a t ih =>
    cases legal with
    | nil => simp [dealt]
    | cons b l =>
      have := ih l
      simp only [dealt, List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      split <;> omega

/-- 608.2b: if every target is still legal, the division happens exactly as announced -/
theorem dealt_all_legal (d : List Nat) : dealt d (d.map (fun _ => true)) = d := by
  induction d with
  | nil => rfl
  | cons a t ih => simp only [dealt, List.map_cons, List.zip_cons_cons] at ih ⊢; simp [ih]

end Divide
