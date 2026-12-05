/-!
# 701.47 amass [type] N
If you control no Army creature, create a 0/0 black [type] Army token; then choose an Army you
control, put N +1/+1 counters on it; it becomes a [type] in addition (701.47a).
Armies = list of (id, plus counters, subtypes).
-/
namespace CR.Amass

structure Army where
  id : Nat
  plus : Nat
  types : List Nat

/-- `fresh` = id for a new token; `pick` = index of the chosen Army -/
def amass (ty n fresh pick : Nat) (as : List Army) : List Army :=
  let as := if as.isEmpty then [⟨fresh, 0, [ty]⟩] else as
  as.modify pick fun a => { a with plus := a.plus + n, types := if a.types.contains ty then a.types else ty :: a.types }

/-- with no Army you end with exactly one, an N/N token -/
theorem amass_empty (ty n fresh : Nat) : amass ty n fresh 0 [] = [⟨fresh, n, [ty]⟩] := by
  simp [amass, List.modify]

/-- with Armies already: no token is created -/
theorem amass_no_token (ty n fresh pick : Nat) (as : List Army) (h : as ≠ []) :
    (amass ty n fresh pick as).length = as.length := by
  cases as with | nil => exact absurd rfl h | cons a t => simp [amass]

/-- the chosen Army gains the type and N counters -/
theorem amass_chosen (ty n fresh pick : Nat) (as : List Army) (a : Army) (h : as[pick]? = some a) :
    (amass ty n fresh pick as)[pick]? = some { a with plus := a.plus + n, types := if a.types.contains ty then a.types else ty :: a.types } := by
  have : as ≠ [] := by intro e; simp [e] at h
  have he : as.isEmpty = false := by cases as <;> simp_all
  simp [amass, he, List.getElem?_modify, h]
end CR.Amass
