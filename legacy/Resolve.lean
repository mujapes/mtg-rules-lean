/-! Resolution with targets (608.2b). On resolution, each target is rechecked; if ALL
targets are now illegal the spell/ability doesn't resolve (it is removed); otherwise
it resolves, and illegal targets are unaffected.
Proved: (1) "doesn't resolve" iff every target is illegal (and there is ≥1 target);
(2) when it resolves, exactly the legal targets are affected; (3) with no targets the
rule never stops resolution. -/

/-- per-target legality at resolution -/
abbrev Tg := List Bool

def fizzles (ts : Tg) : Bool := !ts.isEmpty && ts.all (· == false)

def affected (ts : Tg) : List Bool := if fizzles ts then [] else ts.filter id

theorem no_targets_resolves : fizzles [] = false := rfl

theorem fizzle_iff (ts : Tg) (h : ts ≠ []) :
    fizzles ts = true ↔ ∀ b ∈ ts, b = false := by
  cases ts with
  | nil => exact absurd rfl h
  | cons x r => simp [fizzles]

theorem one_legal_resolves (ts : Tg) (h : true ∈ ts) : fizzles ts = false := by
  cases ts with
  | nil => simp at h
  | cons x r =>
    simp only [fizzles, List.isEmpty, Bool.not_false, Bool.true_and]
    simp only [List.all_eq_false]
    exact ⟨true, h, by decide⟩

theorem affected_legal (ts : Tg) (h : true ∈ ts) : affected ts = ts.filter id := by
  simp [affected, one_legal_resolves ts h]
