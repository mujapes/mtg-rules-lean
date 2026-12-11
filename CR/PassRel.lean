import CR.PassSim
/-!
# Reading one characteristic of one object out of a dependency-scheduled layer group

`grp_rel`: in a layer group scheduled with 613.8 dependency, let `rel` mark the effects that act on a view `P`
(say: one object's colour). If those effects never wait on anything (no dependency of theirs fires) and are in
timestamp order in the group, then the view after the group is just those effects folded in their given order;
every other effect (other objects, other characteristics, rows that wait on each other) leaves the view alone.
This is how a per-characteristic reader is recovered from the one shared pass.
-/
namespace CR.PassRel
open CR CR.LayerPass
variable {χ κ : Type}

/-- takeBest keeps the relative order of the marked elements: it returns the first marked element or an
unmarked one -/
theorem takeBest_rel (b : CEff χ → CEff χ → Bool) (rel : CEff χ → Bool) :
    ∀ (l : List (CEff χ)) (e : CEff χ) (r : List (CEff χ)), takeBest b l = some (e, r) →
    (l.filter rel).Pairwise (fun x y => b x y = true) →
    (rel e = true → (l.filter rel).head? = some e ∧ r.filter rel = (l.filter rel).tail) ∧
    (rel e = false → r.filter rel = l.filter rel)
  | [], _, _, h, _ => by simp [takeBest] at h
  | x :: xs, e, r, h, hs => by
    cases hq : takeBest b xs with
    | none =>
      have hx : xs = [] := by cases xs with
        | nil => rfl
        | cons z zs => obtain ⟨_, _, h2⟩ := takeBest_some b z zs; rw [h2] at hq; cases hq
      subst hx
      simp [takeBest] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun hx => by simp [hx], fun hx => by simp [hx]⟩
    | some p =>
      obtain ⟨y, r'⟩ := p
      have hs' : (xs.filter rel).Pairwise (fun x y => b x y = true) := by
        cases hx : rel x
        · rw [List.filter_cons_of_neg (by simp [hx])] at hs; exact hs
        · rw [List.filter_cons_of_pos hx] at hs; exact (List.pairwise_cons.1 hs).2
      obtain ⟨ih1, ih2⟩ := takeBest_rel b rel xs y r' hq hs'
      have fy : (y :: r').filter rel = xs.filter rel := by
        cases hry : rel y
        · rw [List.filter_cons_of_neg (by simp [hry])]; exact ih2 hry
        · obtain ⟨hh, ht⟩ := ih1 hry
          rw [List.filter_cons_of_pos hry, ht]
          generalize xs.filter rel = F at hh
          cases F with
          | nil => simp at hh
          | cons q qs => simp at hh; rw [hh]; rfl
      have ht : takeBest b (x :: xs) = if b x y then some (x, y :: r') else some (y, x :: r') := by
        simp only [takeBest, hq]
      rw [ht] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨he, hr⟩ := h; subst he; subst hr
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · rw [List.filter_cons_of_pos hx]; exact ⟨rfl, fy⟩
        · have e2 : (x :: xs).filter rel = xs.filter rel := List.filter_cons_of_neg (by simp [hx])
          rw [e2]; exact fy
      · rename_i hb; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨he, hr⟩ := h; subst he; subst hr
        cases hrx : rel x
        · have e1 : (x :: r').filter rel = r'.filter rel := List.filter_cons_of_neg (by simp [hrx])
          have e2 : (x :: xs).filter rel = xs.filter rel := List.filter_cons_of_neg (by simp [hrx])
          rw [e1, e2]
          exact ⟨ih1, ih2⟩
        · have hry : rel y = false := by
            cases hry : rel y
            · rfl
            · exfalso; obtain ⟨hh, _⟩ := ih1 hry
              rw [List.filter_cons_of_pos hrx] at hs
              have hm : y ∈ xs.filter rel := by
                generalize xs.filter rel = F at hh
                cases F with
                | nil => simp at hh
                | cons q qs => simp at hh; subst hh; simp
              exact hb ((List.pairwise_cons.1 hs).1 y hm)
          refine ⟨fun h1 => (by rw [hry] at h1; cases h1), fun _ => ?_⟩
          rw [List.filter_cons_of_pos hrx, List.filter_cons_of_pos hrx, ih2 hry]

/-- THEOREM (one view out of a dependency-scheduled group): marked effects act on the view through φ and never
wait (their dependency never fires), unmarked ones leave the view alone, and the marked ones are in timestamp
order: the view after scheduling is the marked effects folded in their given order -/
theorem sched_rel (P : χ → κ) (dep : χ → CEff χ → CEff χ → Bool) (rel : CEff χ → Bool) (φ : CEff χ → κ → κ) :
    ∀ (n : Nat) (c : χ) (es : List (CEff χ)), es.length ≤ n →
    (∀ e ∈ es, rel e = true → ∀ x, P (e.f x) = φ e (P x)) →
    (∀ e ∈ es, rel e = false → ∀ x, P (e.f x) = P x) →
    (∀ e ∈ es, rel e = true → ∀ x o, dep x e o = false) →
    (es.filter rel).Pairwise (fun a b => a.ts ≤ b.ts) →
    P (sched dep n c es).1 = (es.filter rel).foldl (fun k e => φ e k) (P c)
  | 0, c, es, hl, _, _, _, _ => by
    have : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | n+1, c, [], _, _, _, _, _ => by simp [sched, takeBest]
  | n+1, c, x :: xs, hl, hr, hi, hd, hs => by
    obtain ⟨e, r, he⟩ := takeBest_some (better dep c (x :: xs)) x xs
    have hp := takeBest_perm _ _ e r he
    have hm : ∀ y, y ∈ r → y ∈ x :: xs := fun y hy => hp.subset (List.mem_cons_of_mem _ hy)
    have hem : e ∈ x :: xs := hp.subset (List.mem_cons_self ..)
    have hrl : r.length ≤ n := by have := hp.length_eq; simp at this hl; omega
    have rdy : ∀ y ∈ x :: xs, rel y = true → depRank dep c (x :: xs) y = 0 := by
      intro y hy hry
      have : ready dep c (x :: xs) y = true := by
        unfold ready; simp only [Bool.not_eq_true']
        exact List.any_eq_false.2 (fun o _ => by simp [hd y hy hry c o])
      simp [depRank, this]
    have hsb : ((x :: xs).filter rel).Pairwise (fun a b => better dep c (x :: xs) a b = true) := by
      apply List.Pairwise.imp_of_mem _ hs
      intro a b ha hb hab
      have ha' := List.mem_filter.1 ha; have hb' := List.mem_filter.1 hb
      simp [better, rdy a ha'.1 ha'.2, rdy b hb'.1 hb'.2, hab]
    obtain ⟨k1, k2⟩ := takeBest_rel _ rel _ e r he hsb
    have ih := sched_rel P dep rel φ n (e.f c) r hrl (fun y hy => hr y (hm y hy)) (fun y hy => hi y (hm y hy))
      (fun y hy => hd y (hm y hy))
    simp only [sched, he]
    cases hre : rel e
    · rw [ih (by rw [k2 hre]; exact hs), k2 hre, hi e hem hre]
    · obtain ⟨hh, ht⟩ := k1 hre
      rw [ih (by rw [ht]; exact hs.sublist (List.tail_sublist _)), ht, hr e hem hre]
      cases hq : (x :: xs).filter rel with
      | nil => rw [hq] at hh; simp at hh
      | cons q qs => rw [hq] at hh; simp at hh; subst hh; rfl

theorem grp_rel (P : χ → κ) (dep : χ → CEff χ → CEff χ → Bool) (rel : CEff χ → Bool) (φ : CEff χ → κ → κ)
    (c : χ) (es : List (CEff χ))
    (hr : ∀ e ∈ es, rel e = true → ∀ x, P (e.f x) = φ e (P x))
    (hi : ∀ e ∈ es, rel e = false → ∀ x, P (e.f x) = P x)
    (hd : ∀ e ∈ es, rel e = true → ∀ x o, dep x e o = false)
    (hs : (es.filter rel).Pairwise (fun a b => a.ts ≤ b.ts)) :
    P (grp dep c es) = (es.filter rel).foldl (fun k e => φ e k) (P c) :=
  sched_rel P dep rel φ _ c es (Nat.le_refl _) hr hi hd hs

end CR.PassRel
