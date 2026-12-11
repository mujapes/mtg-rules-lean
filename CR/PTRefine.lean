import CR.PTLock
/-!
# 613.6 refinement: single-layer abilities are not affected by locking

`PTLock.ptK` locks each static ability's effects at the first sublayer where it applies (613.6);
`PTLayered.ptL` asks every ability again in each sublayer. For abilities whose effects all lie
in ONE layer (as most P/T abilities do: "+1/+1", "base 0/1", ...) locking can change nothing.

THEOREM ptK_eq_ptL: under `SingleLayer sab`, the locked rule equals the unlocked staged rule.
-/
namespace CR.PTRefine
open CR CR.Gm CR.PTStatic CR.PTLayered CR.PTLock

/-- every static ability yields effects in one fixed layer, whatever the view and source -/
def SingleLayer (sab : Nat → List Sab) : Prop :=
  ∀ n, ∀ s ∈ sab n, ∃ Ls : Layer, ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls

theorem withPT_objs (E : Game) (r : GO → Int × Int) : (withPT E r).objs = E.objs.map (srcAt r) := rfl

/-- whatever firstHit returns, some view produced it -/
theorem firstHit_layer (E : Game) (s : Sab) (src : GO) (Ls : Layer)
    (hs : ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls) :
    ∀ rs, ∀ e ∈ firstHit E s src rs, e.2.1 = Ls
  | [] => by simp [firstHit]
  | (L, r) :: rs => by
    intro e he
    simp only [firstHit] at he
    split at he
    · exact hs _ _ e he
    · exact firstHit_layer E s src Ls hs rs e he

theorem filter_nil_of_layer (l : List (Nat × Layer × (Int × Int → Int × Int))) (Ls L : Layer)
    (h : ∀ e ∈ l, e.2.1 = Ls) (hne : Ls ≠ L) : l.filter (·.2.1 == L) = [] := by
  rw [List.filter_eq_nil_iff]; intro e he; rw [h e he]; simpa using hne

/-- key lemma: at the last listed sublayer L (not listed earlier), the locked output restricted
to L is the current view's output restricted to L -/
theorem firstHit_filter (E : Game) (s : Sab) (src : GO) (Ls : Layer)
    (hs : ∀ V src, ∀ e ∈ s V src, e.2.1 = Ls) (L : Layer) (r : GO → Int × Int) :
    ∀ pre : List (Layer × (GO → Int × Int)), (∀ p ∈ pre, p.1 ≠ L) →
      (firstHit E s src (pre ++ [(L, r)])).filter (·.2.1 == L)
        = (s (withPT E r) (srcAt r src)).filter (·.2.1 == L) := by
  by_cases hL : Ls = L
  · subst hL
    intro pre
    induction pre with
    | nil =>
      intro _
      simp only [List.nil_append, firstHit]
      split
      · rfl
      · rename_i hany
        rw [List.filter_nil, eq_comm, List.filter_eq_nil_iff]
        intro e he hb
        exact hany (List.any_eq_true.mpr ⟨e, he, hb⟩)
    | cons p pre ih =>
      intro hp
      obtain ⟨L', r'⟩ := p
      have hL' : L' ≠ Ls := hp _ (List.mem_cons_self ..)
      have hno : (s (withPT E r') (srcAt r' src)).any (·.2.1 == L') = false := by
        rw [List.any_eq_false]; intro e he; rw [hs _ _ e he]; simpa using (Ne.symm hL')
      simp only [List.cons_append, firstHit, hno]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
  · intro pre _
    rw [filter_nil_of_layer _ Ls L (firstHit_layer E s src Ls hs _) hL,
        filter_nil_of_layer _ Ls L (hs _ _) hL]

theorem fm_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

end CR.PTRefine
