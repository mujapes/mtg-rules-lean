import CR.PassIndep
/-!
# Simulation for the general layer pass (613.1-613.8): what a projection of the result depends on

`P : χ → κ` is a view of the characteristics (one field, a few fields, or the map of one field over all objects).
`charPass_sim`: two passes started from states with the same view give results with the same view when, layer by
layer, EITHER both passes have the same effects in that layer and those effects (and the 613.8 dependency
relation among them) only read the view, OR every effect of that layer on both sides leaves the view unchanged.
This is how a projection of the one shared pass is compared with a per-characteristic pass, and how a reader is
shown stable under recomputation of unrelated layers.
-/
namespace CR.PassSim
open CR CR.LayerPass
variable {χ κ : Type}

theorem any_congr' {β : Type} (l : List β) (p q : β → Bool) (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem reach_congr (dep dep' : χ → CEff χ → CEff χ → Bool) (c c' : χ) (es : List (CEff χ))
    (hd : ∀ e o, e ∈ es → o ∈ es → dep c e o = dep' c' e o) : ∀ n e f, e ∈ es → reach dep c es n e f = reach dep' c' es n e f
  | 0, _, _, _ => rfl
  | n+1, e, f, he => by
    simp only [reach]
    exact any_congr' es _ _ (fun o ho => by rw [hd e o he ho, reach_congr dep dep' c c' es hd n o f ho])

theorem better_congr (dep dep' : χ → CEff χ → CEff χ → Bool) (c c' : χ) (es : List (CEff χ))
    (hd : ∀ e o, e ∈ es → o ∈ es → dep c e o = dep' c' e o) :
    ∀ x ∈ es, ∀ y ∈ es, better dep c es x y = better dep' c' es x y := by
  have hr : ∀ e, e ∈ es → ready dep c es e = ready dep' c' es e := fun e he => by
    unfold ready; rw [any_congr' es _ _ (fun o ho => by rw [hd e o he ho])]
  have hl : ∀ e, e ∈ es → inLoop dep c es e = inLoop dep' c' es e := fun e he => by
    unfold inLoop; rw [reach_congr dep dep' c c' es hd _ e e he]
  intro x hx y hy; simp only [better, depRank, hr x hx, hr y hy, hl x hx, hl y hy]; rfl

/-- 613.8 scheduling sees only the view: same view in, same view out -/
theorem sched_sim (P : χ → κ) (dep dep' : χ → CEff χ → CEff χ → Bool) :
    ∀ (n : Nat) (c c' : χ) (es : List (CEff χ)), P c = P c' →
    (∀ x y, P x = P y → ∀ e o, e ∈ es → o ∈ es → dep x e o = dep' y e o) →
    (∀ e ∈ es, ∀ x y, P x = P y → P (e.f x) = P (e.f y)) →
    P (sched dep n c es).1 = P (sched dep' n c' es).1
  | 0, _, _, _, hc, _, _ => hc
  | n+1, c, c', es, hc, hd, hf => by
    simp only [sched]
    rw [PassIndep.takeBest_congr _ _ es (better_congr dep dep' c c' es (hd c c' hc))]
    split
    · exact hc
    · rename_i e r he
      have hp := takeBest_perm _ _ e r he
      have hm : ∀ x, x ∈ r → x ∈ es := fun x hx => hp.subset (List.mem_cons_of_mem _ hx)
      exact sched_sim P dep dep' n _ _ r (hf e (hp.subset (List.mem_cons_self ..)) c c' hc)
        (fun x y hxy e o he ho => hd x y hxy e o (hm e he) (hm o ho)) (fun e he => hf e (hm e he))

theorem fold_pres (P : χ → κ) : ∀ (l : List (CEff χ)) (c : χ), (∀ e ∈ l, ∀ x, P (e.f x) = P x) →
    P (l.foldl (fun c e => e.f c) c) = P c
  | [], _, _ => rfl
  | e :: l, c, h => by
    rw [List.foldl_cons, fold_pres P l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)), h e (List.mem_cons_self ..)]

/-- a group whose every effect leaves the view unchanged leaves it unchanged, in any order -/
theorem grp_pres (P : χ → κ) (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ))
    (h : ∀ e ∈ es, ∀ x, P (e.f x) = P x) : P (grp dep c es) = P c := by
  unfold grp; rw [sched_result]
  exact fold_pres P _ c (fun e he => h e ((sched_perm dep _ c es (Nat.le_refl _)).mem_iff.1 he))

/-- what one layer needs for the simulation: the same effects on both sides (same CDA flags, the same 613.8
dependency verdicts on states with the same view) reading only the view, or effects that never change the view -/
def LayerOK (P : χ → κ) (dep dep' : χ → CEff χ → CEff χ → Bool) (isCDA isCDA' : CEff χ → Bool) (L L' : List (CEff χ)) : Prop :=
  (L = L' ∧ (∀ e ∈ L, isCDA e = isCDA' e) ∧
      (∀ x y, P x = P y → ∀ e o, e ∈ L → o ∈ L → depA dep isCDA x e o = depA dep' isCDA' y e o) ∧
      (∀ e ∈ L, ∀ x y, P x = P y → P (e.f x) = P (e.f y))) ∨
    ((∀ e ∈ L, ∀ x, P (e.f x) = P x) ∧ (∀ e ∈ L', ∀ x, P (e.f x) = P x))

theorem stepL_sim (P : χ → κ) (dep dep' : χ → CEff χ → CEff χ → Bool) (isCDA isCDA') (es es' : List (CEff χ)) (c c' : χ)
    (r : Nat) (hc : P c = P c')
    (h : LayerOK P dep dep' isCDA isCDA' (es.filter (·.layer.rank == r)) (es'.filter (·.layer.rank == r))) :
    P (stepL dep isCDA es c r) = P (stepL dep' isCDA' es' c' r) := by
  unfold stepL
  generalize es.filter (·.layer.rank == r) = L at h ⊢
  generalize es'.filter (·.layer.rank == r) = L' at h ⊢
  rcases h with ⟨rfl, hcd, hd, hf⟩ | ⟨hp, hp'⟩
  · have e1 : L.filter isCDA = L.filter isCDA' := List.filter_congr (fun e he => hcd e he)
    have e2 : L.filter (fun x => !isCDA x) = L.filter (fun x => !isCDA' x) :=
      List.filter_congr (fun e he => by rw [hcd e he])
    show P (grp _ (grp _ c _) _) = P (grp _ (grp _ c' _) _)
    rw [← e1, ← e2]
    have hd' : ∀ (M : List (CEff χ)), (∀ x, x ∈ M → x ∈ L) → ∀ x y, P x = P y → ∀ e o, e ∈ M → o ∈ M →
        depA dep isCDA x e o = depA dep' isCDA' y e o := fun M hM x y hxy e o he ho => hd x y hxy e o (hM e he) (hM o ho)
    unfold grp
    apply sched_sim P _ _ _ _ _ _ _ (hd' _ (fun x hx => (List.mem_filter.1 hx).1)) (fun e he => hf e (List.mem_filter.1 he).1)
    apply sched_sim P _ _ _ _ _ _ hc (hd' _ (fun x hx => (List.mem_filter.1 hx).1)) (fun e he => hf e (List.mem_filter.1 he).1)
  · rw [grp_pres P _ _ _ (fun e he => hp e (List.mem_filter.1 he).1),
      grp_pres P _ _ _ (fun e he => hp e (List.mem_filter.1 he).1),
      grp_pres P _ _ _ (fun e he => hp' e (List.mem_filter.1 he).1),
      grp_pres P _ _ _ (fun e he => hp' e (List.mem_filter.1 he).1)]
    exact hc

/-- THEOREM (simulation of the general pass): same view at the start + every layer either identical and
view-reading, or view-preserving on both sides => same view of the result -/
theorem charPass_sim (P : χ → κ) (dep dep' : χ → CEff χ → CEff χ → Bool) (isCDA isCDA') (es es' : List (CEff χ)) (c c' : χ)
    (hc : P c = P c')
    (h : ∀ r, LayerOK P dep dep' isCDA isCDA' (es.filter (·.layer.rank == r)) (es'.filter (·.layer.rank == r))) :
    P (charPass dep isCDA c es) = P (charPass dep' isCDA' c' es') := by
  unfold charPass
  generalize List.range' 1 10 = l
  induction l generalizing c c' with
  | nil => exact hc
  | cons r t ih => simp only [List.foldl_cons]; exact ih _ _ (stepL_sim P dep dep' isCDA isCDA' es es' c c' r hc (h r))

/-- THEOREM (a view no effect touches): the pass leaves it as it started -/
theorem charPass_pres (P : χ → κ) (dep : χ → CEff χ → CEff χ → Bool) (isCDA) (es : List (CEff χ)) (c : χ)
    (h : ∀ e ∈ es, ∀ x, P (e.f x) = P x) : P (charPass dep isCDA c es) = P c :=
  LayerMap.charPass_inv (fun x => P x = P c) dep isCDA c es rfl (fun e he x hx => by rw [h e he x, hx])

end CR.PassSim
