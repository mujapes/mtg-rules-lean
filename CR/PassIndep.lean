import CR.LayerMap
/-!
# The pass lemma (un-guard step 2, 12-11): no dependency within a group => timestamp order
`sched_indep`: a dependency relation that never fires among the group's effects schedules exactly as no
dependency at all, so (`grp_indep`) a ts-sorted group is folded in order. `pass_indep`: the general
layer-map pass (own effects + store rows, one layer, no CDA row, no row whose reach changes) is the plain
fold of the 613.7 order of all its effects: store rows no longer need to be assumed away.
-/
namespace CR.PassIndep
open CR CR.LayerPass CR.LayerMap
variable {χ α : Type}

theorem takeBest_congr (b b' : CEff χ → CEff χ → Bool) : ∀ (l : List (CEff χ)),
    (∀ x ∈ l, ∀ y ∈ l, b x y = b' x y) → takeBest b l = takeBest b' l
  | [], _ => rfl
  | x :: xs, h => by
    have ih := takeBest_congr b b' xs (fun a ha c hc => h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc))
    unfold takeBest; rw [ih]
    cases hq : takeBest b' xs with
    | none => rfl
    | some p =>
      obtain ⟨y, r⟩ := p
      have hym : y ∈ xs := (takeBest_perm b' xs y r hq).subset (List.mem_cons_self ..)
      simp only [h x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hym)]

theorem ready_of (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ)) (e : CEff χ)
    (h : ∀ o ∈ es, dep c e o = false) : ready dep c es e = true := by
  unfold ready
  have : (es.any fun o => o.ts != e.ts && dep c e o) = false :=
    List.any_eq_false.2 (fun o ho => by simp [h o ho])
  rw [this]; rfl

/-- no dependency among the group: the 613.8 order is the no-dependency order -/
theorem better_indep (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (es : List (CEff χ))
    (h : ∀ e ∈ es, ∀ o ∈ es, dep c e o = false) :
    ∀ x ∈ es, ∀ y ∈ es, better dep c es x y = better noDep c es x y := by
  intro x hx y hy
  have rx : depRank dep c es x = 0 := by simp [depRank, ready_of dep c es x (fun o ho => h x hx o ho)]
  have ry : depRank dep c es y = 0 := by simp [depRank, ready_of dep c es y (fun o ho => h y hy o ho)]
  simp only [better, rx, ry, depRank_noDep]

/-- THEOREM (613.8 + 613.7): a dependency relation that never fires within the group schedules it exactly
as no dependency does (for every state reached) -/
theorem sched_indep (dep : χ → CEff χ → CEff χ → Bool) : ∀ (n : Nat) (c : χ) (l : List (CEff χ)),
    (∀ c' : χ, ∀ e ∈ l, ∀ o ∈ l, dep c' e o = false) → sched dep n c l = sched noDep n c l := by
  intro n; induction n with
  | zero => intro c l _; rfl
  | succ n ih =>
    intro c l h
    unfold sched
    rw [takeBest_congr (better dep c l) (better noDep c l) l (better_indep dep c l (h c))]
    cases hq : takeBest (better noDep c l) l with
    | none => rfl
    | some p =>
      obtain ⟨e, r⟩ := p
      have sub : ∀ a ∈ r, a ∈ l := fun a ha => (takeBest_perm _ l e r hq).subset (List.mem_cons_of_mem _ ha)
      simp only
      rw [ih (e.f c) r (fun c' a ha b hb => h c' a (sub a ha) b (sub b hb))]

/-- THEOREM: a timestamp-sorted group with no dependency inside is applied in timestamp order -/
theorem grp_indep (dep : χ → CEff χ → CEff χ → Bool) (c : χ) (l : List (CEff χ))
    (h : ∀ c' : χ, ∀ e ∈ l, ∀ o ∈ l, dep c' e o = false) (hs : l.Pairwise (fun a b => a.ts ≤ b.ts)) :
    grp dep c l = l.foldl (fun c e => e.f c) c := by
  unfold grp; rw [sched_indep dep _ c l h]; exact sched_sorted c _ l (Nat.le_refl _) hs

theorem mem_zw {β : Type} (f : Nat → Row α → β) : ∀ (ks : List Nat) (rs : List (Row α)) (e : β),
    e ∈ List.zipWith f ks rs → ∃ k, ∃ r ∈ rs, e = f k r
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: ks, r :: rs, e, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k, r, List.mem_cons_self .., h⟩
    · obtain ⟨k', r', hr', he⟩ := mem_zw f ks rs e h
      exact ⟨k', r', List.mem_cons_of_mem _ hr', he⟩

theorem mem_ces (rs : List (Row α)) (e : CEff (M α)) (h : e ∈ ces rs) : ∃ k, ∃ r ∈ rs, e = Row.ce k r := by
  unfold ces at h
  exact mem_zw _ _ _ e h

/-- THE PASS LEMMA (613.1 + 613.3 + 613.7 + 613.8): own effects and store rows of one layer, no CDA row,
no row whose reach any effect changes: the general pass = every effect folded in 613.7 order -/
theorem pass_indep (ids : List Nat) (base : M α) (i : Nat) (pre : List (CEff α)) (rs : List (Row α)) (L : Layer)
    (hL : ∀ e ∈ pre, e.layer = L) (hR : ∀ r ∈ rs, r.layer = L) (hc : ∀ r ∈ rs, r.cda = false)
    (hd : ∀ m e o, depR ids rs m e o = false) :
    LayerMap.pass ids base i pre rs = (order (pre.map (lift i) ++ ces rs)).foldl (fun c e => e.f c) base := by
  unfold LayerMap.pass
  have hlay : ∀ e ∈ order (pre.map (lift i) ++ ces rs), e.layer = L := by
    intro e he
    rw [order, List.mem_mergeSort, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact hL x hx
    · obtain ⟨k, r, hr, rfl⟩ := mem_ces rs e he; exact hR r hr
  have hcd : ∀ e, cdaR rs e = false := by
    intro e; unfold cdaR rowOf; split
    · cases hk : rs[e.pos - rowKey]? with
      | none => rfl
      | some r => simp [hc r (List.mem_of_getElem? hk)]
    · rfl
  rw [charPass_one _ _ _ _ L hlay]
  have h0 : (order (pre.map (lift i) ++ ces rs)).filter (cdaR rs) = [] :=
    List.filter_eq_nil_iff.2 (fun e _ => by simp [hcd e])
  have h1 : (order (pre.map (lift i) ++ ces rs)).filter (fun e => !cdaR rs e) = order (pre.map (lift i) ++ ces rs) :=
    List.filter_eq_self.2 (fun e _ => by simp [hcd e])
  rw [h0, h1]
  have hs : (order (pre.map (lift i) ++ ces rs)).Pairwise (fun a b => a.ts ≤ b.ts) :=
    (order_sorted _).imp_of_mem (fun {a b} ha hb h => by
      simp only [before, hlay a ha, hlay b hb] at h; simp at h; omega)
  exact grp_indep _ _ _ (fun c' e _ o _ => by simp [depA, hd]) hs

end CR.PassIndep
