import CR.Layers
/-!
# The 613.7 order commutes with taking a sub-collection of effects

`filter_order`: sorting the effects of a layer (613.7: layer, timestamp, APNAP key, text position; a stable sort,
ties keep their given order) and then keeping only some of them gives the same list as keeping them first and
sorting afterwards. Used to read ONE object's / ONE characteristic's effects out of the one shared layer pass.
-/
namespace CR.SortFilter
open List
variable {α : Type}

/-- a sorted permutation is unique when the order is antisymmetric on its elements -/
theorem sorted_unique (R : α → α → Bool) : ∀ (l1 l2 : List α), l1.Perm l2 → l1.Pairwise (fun a b => R a b = true) →
    l2.Pairwise (fun a b => R a b = true) → (∀ a ∈ l1, ∀ b ∈ l1, R a b = true → R b a = true → a = b) → l1 = l2
  | [], _, hp, _, _, _ => (List.nil_perm.1 hp).symm
  | _ :: _, [], hp, _, _, _ => absurd hp.length_eq (by simp)
  | a :: t, b :: u, hp, h1, h2, ha => by
    have hb : b ∈ a :: t := hp.symm.subset (mem_cons_self ..)
    have hai : a ∈ b :: u := hp.subset (mem_cons_self ..)
    have hab : a = b := by
      rcases mem_cons.1 hb with e | hbt
      · exact e.symm
      · rcases mem_cons.1 hai with e | hau
        · exact e
        · exact ha a (mem_cons_self ..) b hb ((pairwise_cons.1 h1).1 b hbt) ((pairwise_cons.1 h2).1 a hau)
    subst hab
    rw [sorted_unique R t u hp.cons_inv (pairwise_cons.1 h1).2 (pairwise_cons.1 h2).2
      (fun x hx y hy => ha x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy))]

/-- position of an index in a list of indices -/
def pos (S : List Nat) (j : Nat) : Nat := S.idxOf j

theorem reindex (X : List (α × Nat)) (hX : X.Pairwise (fun a b => a.2 < b.2)) (k : Nat) :
    X.map (fun x => (x.1, k + pos (X.map (·.2)) x.2)) = (X.map (·.1)).zipIdx k := by
  induction X generalizing k with
  | nil => rfl
  | cons x X ih =>
    simp only [map_cons, zipIdx_cons, pos, idxOf_cons_self, Nat.add_zero]
    congr 1
    rw [← ih (pairwise_cons.1 hX).2 (k + 1)]
    apply map_congr_left; intro y hy
    have hne : (x.2 == y.2) = false := by
      have := (pairwise_cons.1 hX).1 y hy; simp; omega
    simp only [pos, idxOf_cons, hne, Bool.false_eq_true, ite_false, cond_false]; congr 1; omega

theorem pos_mono (X : List (α × Nat)) (hX : X.Pairwise (fun a b => a.2 < b.2)) :
    ∀ a ∈ X, ∀ b ∈ X, (a.2 ≤ b.2 ↔ pos (X.map (·.2)) a.2 ≤ pos (X.map (·.2)) b.2) := by
  induction X with
  | nil => intro a ha; simp at ha
  | cons x X ih =>
    intro a ha b hb
    have hx := (pairwise_cons.1 hX).1
    have tl := ih (pairwise_cons.1 hX).2
    have pt : ∀ y ∈ X, pos ((x :: X).map (·.2)) y.2 = pos (X.map (·.2)) y.2 + 1 := by
      intro y hy; have := hx y hy
      have hne : (x.2 == y.2) = false := by simp; omega
      simp only [pos, map_cons, idxOf_cons, hne, Bool.false_eq_true, ite_false, cond_false]
    have p0 : pos ((x :: X).map (·.2)) x.2 = 0 := by simp [pos]
    rcases mem_cons.1 ha with rfl | ha' <;> rcases mem_cons.1 hb with rfl | hb'
    · simp
    · rw [p0, pt b hb']; have := hx b hb'; constructor <;> intro <;> omega
    · rw [p0, pt a ha']; have := hx a ha'; constructor <;> intro <;> omega
    · rw [pt a ha', pt b hb']; have := tl a ha' b hb'; omega

/-- sorting pairs whose indices increase, then forgetting the indices, is sorting the values (stable) -/
theorem sort_reindex (le : α → α → Bool) (X : List (α × Nat)) (hX : X.Pairwise (fun a b => a.2 < b.2)) :
    (mergeSort X (zipIdxLE le)).map (·.1) = mergeSort (X.map (·.1)) le := by
  let f : α × Nat → α × Nat := fun x => (x.1, 0 + pos (X.map (·.2)) x.2)
  have hf : (mergeSort X (zipIdxLE le)).map f = (X.map f).mergeSort (zipIdxLE le) := by
    apply map_mergeSort; intro a ha b hb
    simp only [zipIdxLE, f, Nat.zero_add]
    have := pos_mono X hX a ha b hb
    split <;> (try split) <;> simp [this]
  have h1 : (mergeSort X (zipIdxLE le)).map (·.1) = ((mergeSort X (zipIdxLE le)).map f).map (·.1) := by
    rw [map_map]; rfl
  rw [h1, hf, reindex X hX 0, mergeSort_zipIdx]

theorem zipIdx_inc (l : List α) (k : Nat) : (l.zipIdx k).Pairwise (fun a b => a.2 < b.2) := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    rw [zipIdx_cons]; apply pairwise_cons.2; refine ⟨?_, ih (k + 1)⟩
    intro b hb; have := le_snd_of_mem_zipIdx hb; simp; omega

/-- THEOREM: a stable sort commutes with filtering (total preorder) -/
theorem filter_mergeSort (le : α → α → Bool) (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) (p : α → Bool) (l : List α) :
    (mergeSort l le).filter p = mergeSort (l.filter p) le := by
  have tr := zipIdxLE_trans (le := le) trans
  have to := zipIdxLE_total (le := le) total
  let L := l.zipIdx
  have hL := zipIdx_inc l 0
  have claim : (mergeSort L (zipIdxLE le)).filter (fun x => p x.1) = mergeSort (L.filter (fun x => p x.1)) (zipIdxLE le) := by
    apply sorted_unique (zipIdxLE le)
    · exact ((mergeSort_perm L _).filter _).trans (mergeSort_perm _ _).symm
    · exact (pairwise_mergeSort tr to L).filter _
    · exact pairwise_mergeSort tr to _
    · intro a ha b hb hab hba
      have ma := (mergeSort_perm L _).subset (mem_filter.1 ha).1
      have mb := (mergeSort_perm L _).subset (mem_filter.1 hb).1
      have e2 : a.2 = b.2 := by
        simp only [zipIdxLE] at hab hba; by_cases h1 : le a.1 b.1 <;> by_cases h2 : le b.1 a.1 <;> simp_all <;> omega
      have := mem_zipIdx_iff_getElem?.1 ma; have := mem_zipIdx_iff_getElem?.1 mb
      apply Prod.ext _ e2; simp_all
  have lhs : (mergeSort l le).filter p = ((mergeSort L (zipIdxLE le)).filter (fun x => p x.1)).map (·.1) := by
    rw [← mergeSort_zipIdx, filter_map]; rfl
  rw [lhs, claim, sort_reindex le _ (hL.filter _)]
  have e : (L.filter (fun x => p x.1)).map (·.1) = l.filter p := by
    rw [show (fun x : α × Nat => p x.1) = p ∘ (·.1) from rfl, ← List.filter_map]; simp [L]
  rw [e]

/-- THEOREM (613.7 order and sub-collections): sorting a layer's effects then keeping some = keeping them then
sorting -/
theorem filter_order {χ : Type} (p : CEff χ → Bool) (l : List (CEff χ)) : (order l).filter p = order (l.filter p) :=
  filter_mergeSort before (fun a b c h1 h2 => before_trans a b c h1 h2)
    (fun a b => by rcases before_total a b with h | h <;> simp [h]) p l

end CR.SortFilter
