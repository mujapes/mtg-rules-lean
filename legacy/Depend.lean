/-! Dependency (613.8a-c). Effects in one layer, kept in timestamp order.
`dep rem e f` = "e depends on f" judged on the CURRENT remaining set (613.8c re-evaluation).
Rule as read: apply the earliest effect that depends on no remaining effect; if every
remaining effect waits on another (all in loops / chains into loops), 613.8b's loop
clause applies -> timestamp order, i.e. the earliest remaining.
Proved: (1) progress: a nonempty set always yields a next effect, which is in the set;
(2) termination: exactly |effects| applications; (3) the output is a reordering
with the same length; order_perm: each effect exactly once. Determinism is by
construction. Open (noted in HOLES): 613.8b says the loop members are applied in
timestamp order but is silent on effects that depend on a loop without being in it;
this model treats them by the same fallback. -/

abbrev E := Nat   -- effect = its timestamp; list kept ascending

def ready (dep : List E → E → E → Bool) (rem : List E) (e : E) : Bool :=
  !(rem.any fun f => f != e && dep rem e f)

def pick (dep : List E → E → E → Bool) (rem : List E) : Option E :=
  match rem.find? (ready dep rem) with
  | some e => some e
  | none => rem.head?

theorem pick_some (dep : List E → E → E → Bool) (rem : List E) (h : rem ≠ []) :
    ∃ e, pick dep rem = some e ∧ e ∈ rem := by
  unfold pick
  cases hf : rem.find? (ready dep rem) with
  | some e => exact ⟨e, rfl, List.mem_of_find?_eq_some hf⟩
  | none =>
    cases rem with
    | nil => exact absurd rfl h
    | cons x r => exact ⟨x, rfl, by simp⟩

/-- apply all: fuel = length, each step removes the picked effect -/
def order (dep : List E → E → E → Bool) : Nat → List E → List E
  | 0, _ => []
  | n + 1, rem =>
    match pick dep rem with
    | none => []
    | some e => e :: order dep n (rem.erase e)

theorem order_len (dep : List E → E → E → Bool) :
    ∀ (rem : List E), (order dep rem.length rem).length = rem.length := by
  intro rem
  induction h : rem.length generalizing rem with
  | zero => simp [order]
  | succ n ih =>
    have hne : rem ≠ [] := by intro c; simp [c] at h
    obtain ⟨e, he, hm⟩ := pick_some dep rem hne
    simp only [order, he, List.length_cons]
    have : (rem.erase e).length = n := by rw [List.length_erase_of_mem hm]; omega
    rw [ih _ this]

/-- 3'. every effect is applied exactly once: the order is a permutation of the set -/
theorem order_perm (dep : List E → E → E → Bool) :
    ∀ (rem : List E), List.Perm (order dep rem.length rem) rem := by
  intro rem
  induction h : rem.length generalizing rem with
  | zero => simp at h; subst h; simp [order]
  | succ n ih =>
    have hne : rem ≠ [] := by intro c; simp [c] at h
    obtain ⟨e, he, hm⟩ := pick_some dep rem hne
    simp only [order, he]
    have hl : (rem.erase e).length = n := by rw [List.length_erase_of_mem hm]; omega
    exact ((ih _ hl).cons e).trans (List.perm_cons_erase hm).symm
