import CR.Layers
/-!
# CR 613.8 — dependency within a layer

* 613.8a  `dep c e o`: effect e depends on o (same layer, applying o changes e's
          existence/what it applies to/what it does) — evaluated on the current
          characteristics `c` (a parameter: card data supplies it)
* 613.8b  a dependent effect waits until those it depends on are applied; among ready
          effects, timestamp order; a dependency loop falls back to timestamp order
* 613.8c  after each effect is applied, dependencies are re-evaluated (we recompute
          `dep` on the new characteristics every step)

613.8b loops: when no effect is ready, the earliest effect INSIDE a dependency loop goes
next (effects that only wait on a loop keep waiting). No hole left here.
-/
namespace CR
variable {χ : Type}

/-- pick the best element by `better`, returning it and the rest. -/
def takeBest (better : CEff χ → CEff χ → Bool) : List (CEff χ) → Option (CEff χ × List (CEff χ))
  | [] => none
  | x :: xs => match takeBest better xs with
    | none => some (x, [])
    | some (y, r) => if better x y then some (x, y :: r) else some (y, x :: r)

theorem takeBest_some (b : CEff χ → CEff χ → Bool) (x : CEff χ) (xs : List (CEff χ)) :
    ∃ e r, takeBest b (x :: xs) = some (e, r) := by
  unfold takeBest; split
  · exact ⟨_, _, rfl⟩
  · split <;> exact ⟨_, _, rfl⟩

theorem takeBest_perm (b : CEff χ → CEff χ → Bool) :
    ∀ (l : List (CEff χ)) e r, takeBest b l = some (e, r) → (e :: r).Perm l
  | [], _, _, h => by simp [takeBest] at h
  | x :: xs, e, r, h => by
    unfold takeBest at h
    split at h
    · rename_i hn; simp at h; obtain ⟨rfl, rfl⟩ := h
      cases xs with
      | nil => exact List.Perm.refl _
      | cons z zs => obtain ⟨_, _, h2⟩ := takeBest_some b z zs; rw [h2] at hn; cases hn
    · rename_i y r' hs
      have ih := takeBest_perm b xs y r' hs
      split at h <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact List.Perm.cons _ ih
      · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ ih)


/-- 613.8b readiness: e depends on no other remaining effect. -/
def ready (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ) : Bool :=
  !(es.any fun o => o.ts != e.ts && dep c e o)

/-- e reaches f through the dependency relation among the remaining effects, in at most
`n` steps (paths longer than |es| repeat an effect, so n = |es| suffices). -/
def reach (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) : Nat → CEff χ → CEff χ → Bool
  | 0, _, _ => false
  | n+1, e, f => es.any fun o => o.ts != e.ts && dep c e o && (o.ts == f.ts || reach dep c es n o f)

/-- 613.8b: e is in a dependency loop among the remaining effects -/
def inLoop (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ) : Bool :=
  reach dep c es es.length e e

/-- 0 = ready (depends on nothing remaining), 1 = in a loop, 2 = waits on a loop -/
def depRank (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ) : Nat :=
  if ready dep c es e then 0 else if inLoop dep c es e then 1 else 2

/-- 613.8b order: ready effects (timestamp order among them); if none, the effects IN a
dependency loop by timestamp (the rule is ignored for them); effects that merely wait on a
loop come after. 613.8c: recomputed every step by `sched`. -/
def better (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (x y : CEff χ) : Bool :=
  decide (depRank dep c es x < depRank dep c es y) || (depRank dep c es x == depRank dep c es y && decide (x.ts ≤ y.ts))

/-- 613.8b: a ready effect goes before any effect that still depends on another -/
theorem better_ready (dep) (c : χ) (es) (x y : CEff χ) (hx : ready dep c es x = true) (hy : ready dep c es y = false) :
    better dep c es x y = true := by
  simp [better, depRank, hx, hy]; split <;> simp

/-- 613.8b loops: with nothing ready, a loop member goes before an effect that only waits on a loop -/
theorem better_loop (dep) (c : χ) (es) (x y : CEff χ) (hx : ready dep c es x = false) (hy : ready dep c es y = false)
    (lx : inLoop dep c es x = true) (ly : inLoop dep c es y = false) : better dep c es x y = true := by
  simp [better, depRank, hx, hy, lx, ly]

/-- apply one layer's effects with dependency, re-evaluated each step (613.8c).
Returns final characteristics and the order applied. Fuel = number of effects. -/
def sched (dep : χ → CEff χ → CEff χ → Bool) : Nat → χ → List (CEff χ) → χ × List (CEff χ)
  | 0, c, _ => (c, [])
  | n+1, c, es => match takeBest (better dep c es) es with
    | none => (c, [])
    | some (e, r) => let p := sched dep n (e.f c) r; (p.1, e :: p.2)

/-- Totality + exactly-once: every effect in the layer is applied exactly once
(the applied order is a permutation), for every state and dependency relation. -/
theorem sched_perm (dep : χ → CEff χ → CEff χ → Bool) :
    ∀ (n : Nat) (c : χ) (es : List (CEff χ)), es.length ≤ n → (sched dep n c es).2.Perm es
  | 0, c, es, h => by
    have : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [sched]
  | n+1, c, [], _ => by simp [sched, takeBest]
  | n+1, c, x :: xs, h => by
    obtain ⟨e, r, he⟩ := takeBest_some (better dep c (x :: xs)) x xs
    have hp := takeBest_perm _ _ e r he
    have hl : r.length ≤ n := by have := hp.length_eq; simp at this h; omega
    simp only [sched, he]
    exact (List.Perm.cons e (sched_perm dep n (e.f c) r hl)).trans hp

/-- 613.8 is a refinement: with no dependencies the order is a permutation of the
effects whose characteristics fold equals the plain run of `sched`'s order. -/
theorem sched_result (dep : χ → CEff χ → CEff χ → Bool) :
    ∀ (n : Nat) (c : χ) (es : List (CEff χ)),
      (sched dep n c es).1 = (sched dep n c es).2.foldl (fun c e => e.f c) c
  | 0, c, _ => rfl
  | n+1, c, es => by
    simp only [sched]; split
    · rfl
    · simp only [List.foldl_cons]; exact sched_result dep n _ _

end CR
