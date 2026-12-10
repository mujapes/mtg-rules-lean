import CR.PileOrder
import CR.Window
/-!
# 603.3b / 405.3 on the real priority window: putAll = Pile.pushAll (GAPS 306, PileOrder wired)

`Window.putAll` (the 117.5 window of the real game loop: wsys / GamePrio) puts the waiting
triggered abilities on the stack one at a time in APNAP order (a stable merge sort by APNAP rank).
`Pile.pushAll` is the 405.3 rule for several objects put on the stack at once: each player's
block in their own order, active player's block lowest. Here: they are the same function, with
player r's block = the abilities of the player of APNAP rank r, in the order they are pushed
(the last pushed on top), for every n > 0 seats and every waiting list.

General lemma used: a list sorted stably by a key bounded by n is the flatten of its per-key
filters (`sorted_eq_flatten_filters`), and merge sort keeps each key's filter (`mergeSort_filter_key`).
-/
namespace CR.PileWin

open CR

variable {α : Type}

/-- a list sorted by key with every key ≥ m: the key-m elements come first -/
theorem split_min (k : α → Nat) (m : Nat) : ∀ (L : List α),
    L.Pairwise (fun a b => k a ≤ k b) → (∀ x ∈ L, m ≤ k x) →
    L = L.filter (fun x => k x == m) ++ L.filter (fun x => !(k x == m))
  | [], _, _ => rfl
  | a :: t, hs, hb => by
    have ht := split_min k m t hs.of_cons (fun x hx => hb x (List.mem_cons_of_mem a hx))
    by_cases h : k a = m
    · simp only [List.filter_cons, h, beq_self_eq_true, ite_true, Bool.not_true, Bool.false_eq_true,
        ite_false, List.cons_append]
      exact congrArg (a :: ·) ht
    · have hma : m < k a := Nat.lt_of_le_of_ne (hb a (List.mem_cons_self ..)) (Ne.symm h)
      have hall : ∀ x ∈ t, m < k x := fun x hx => Nat.lt_of_lt_of_le hma (List.rel_of_pairwise_cons hs hx)
      have h1 : t.filter (fun x => k x == m) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; have := hall x hx; simp; omega
      have h2 : t.filter (fun x => !(k x == m)) = t := by
        rw [List.filter_eq_self]; intro x hx; have := hall x hx; simp; omega
      have hb' : (k a == m) = false := by simp [h]
      simp only [List.filter_cons, hb', Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        h1, h2, List.nil_append]

/-- a list sorted by a key with values in [m, m+n) is the flatten of its per-key filters -/
theorem sorted_eq_flatten_filters_aux (k : α → Nat) : ∀ (n m : Nat) (L : List α),
    L.Pairwise (fun a b => k a ≤ k b) → (∀ x ∈ L, m ≤ k x ∧ k x < m + n) →
    L = ((List.range' m n).map fun r => L.filter (fun x => k x == r)).flatten
  | 0, m, L, _, hb => by
    cases L with
    | nil => rfl
    | cons a t => have := hb a (List.mem_cons_self ..); omega
  | n + 1, m, L, hs, hb => by
    have hsplit := split_min k m L hs (fun x hx => (hb x hx).1)
    let L' := L.filter (fun x => !(k x == m))
    have hs' : L'.Pairwise (fun a b => k a ≤ k b) := hs.filter _
    have hb' : ∀ x ∈ L', m + 1 ≤ k x ∧ k x < m + 1 + n := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have := hb x hx'.1
      have hne : k x ≠ m := by simpa using hx'.2
      omega
    have ih := sorted_eq_flatten_filters_aux k n (m + 1) L' hs' hb'
    have hcongr : ((List.range' (m + 1) n).map fun r => L'.filter (fun x => k x == r)) =
        ((List.range' (m + 1) n).map fun r => L.filter (fun x => k x == r)) := by
      apply List.map_congr_left
      intro r hr
      have hr' := (List.mem_range'_1.mp hr).1
      simp only [L', List.filter_filter]
      congr 1; funext x
      by_cases h : k x = r
      · have : k x ≠ m := by omega
        simp [h]; omega
      · simp [h]
    rw [List.range'_succ, List.map_cons, List.flatten_cons, ← hcongr, ← ih]
    exact hsplit

/-- merge sort by a total preorder from a key keeps each key's elements in their input order -/
theorem mergeSort_filter_key (k : α → Nat) (L : List α) (r : Nat) :
    (L.mergeSort fun a b => k a ≤ k b).filter (fun x => k x == r) = L.filter (fun x => k x == r) := by
  have hsub : (L.filter (fun x => k x == r)).Sublist (L.mergeSort fun a b => k a ≤ k b) := by
    apply List.sublist_mergeSort
    · intro a b c hab hbc; simp at *; omega
    · intro a b; simp; omega
    · apply List.Pairwise.imp_of_mem (R := fun _ _ => True)
      · intro a b ha hb _
        have ha' := (List.mem_filter.mp ha).2; have hb' := (List.mem_filter.mp hb).2
        simp at ha' hb' ⊢; omega
      · exact List.pairwise_of_forall (fun _ _ => trivial)
    · exact List.filter_sublist
  have h2 : (L.filter (fun x => k x == r)).Sublist
      ((L.mergeSort fun a b => k a ≤ k b).filter (fun x => k x == r)) := by
    have := hsub.filter (fun x => k x == r)
    rwa [List.filter_filter, show (fun x => (k x == r) && (k x == r)) = (fun x => k x == r) by
      funext x; simp] at this
  have hlen : ((L.mergeSort fun a b => k a ≤ k b).filter (fun x => k x == r)).length =
      (L.filter (fun x => k x == r)).length :=
    ((List.mergeSort_perm L _).filter _).length_eq
  exact (h2.eq_of_length hlen.symm).symm

/-- 603.3b APNAP order = per-rank blocks, active player's first, each in input order -/
theorem apnap_eq_blocks {τ : Type} (n active : Nat) (hn : 0 < n) (ws : List (Waiting τ)) :
    apnap n active ws =
      ((List.range n).map fun r => ws.filter (fun w => rank n active w.ctrl == r)).flatten := by
  have hs := apnap_sorted n active ws
  have hb : ∀ x ∈ apnap n active ws, 0 ≤ rank n active x.ctrl ∧ rank n active x.ctrl < 0 + n :=
    fun x _ => ⟨Nat.zero_le _, by simp only [rank, Nat.zero_add]; exact Nat.mod_lt _ hn⟩
  have h := sorted_eq_flatten_filters_aux (fun w : Waiting τ => rank n active w.ctrl) n 0 _ hs hb
  rw [h, List.range_eq_range']
  congr 1
  apply List.map_congr_left
  intro r _
  exact mergeSort_filter_key (fun w : Waiting τ => rank n active w.ctrl) ws r

/-- pushing one at a time = the reversed list on top -/
theorem foldl_push {τ : Type} (l : List (Waiting τ)) (stack : List τ) :
    l.foldl (fun st w => w.ab :: st) stack = (l.map Waiting.ab).reverse ++ stack := by
  induction l generalizing stack with
  | nil => rfl
  | cons w t ih => simp [ih]

/-- the 405.3 groups of the window: player of APNAP rank r's abilities, top first -/
def groups {τ : Type} (n active : Nat) (ws : List (Waiting τ)) : List (List τ) :=
  (List.range n).map fun r => ((ws.filter (fun w => rank n active w.ctrl == r)).map Waiting.ab).reverse

/-- GAPS 306: the real window's putAll IS the 405.3 / 603.3b pile rule pushAll -/
theorem putAll_eq_pushAll {τ : Type} (n active : Nat) (hn : 0 < n) (ws : List (Waiting τ))
    (stack : List τ) : putAll n active ws stack = Pile.pushAll stack (groups n active ws) := by
  unfold putAll Pile.pushAll groups
  rw [foldl_push, apnap_eq_blocks n active hn, List.map_flatten, List.reverse_flatten,
    List.map_map]
  simp only [List.map_map]; rfl

/-- each player's own abilities keep the order chosen (input order, last pushed on top) on the
real stack -/
theorem window_own_order {τ : Type} (n active : Nat) (hn : 0 < n) (ws : List (Waiting τ))
    (stack : List τ) (r : Nat) (hr : r < n) :
    ((ws.filter (fun w => rank n active w.ctrl == r)).map Waiting.ab).reverse.Sublist
      (putAll n active ws stack) := by
  rw [putAll_eq_pushAll n active hn]
  apply Pile.pushAll_own_order
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

/-- the active player's (rank 0) abilities are lowest: directly on the old stack -/
theorem window_ap_lowest {τ : Type} (n active : Nat) (hn : 0 < n) (ws : List (Waiting τ))
    (stack : List τ) : ∃ above, putAll n active ws stack =
      above ++ (((ws.filter (fun w => rank n active w.ctrl == 0)).map Waiting.ab).reverse ++ stack) := by
  rw [putAll_eq_pushAll n active hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold groups
  rw [List.range_succ_eq_map, List.map_cons, Pile.pushAll_ap_lowest]
  exact ⟨_, rfl⟩

end CR.PileWin
