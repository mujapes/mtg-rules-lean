/-!
# CR 613 — Interaction of continuous effects (layers)

* 613.1   an object's characteristics are found by starting from its copiable values
          (base) and applying continuous effects in layer order:
          1 copy, 2 control, 3 text, 4 type, 5 color, 6 ability,
          7a characteristic-defining P/T, 7b P/T setting, 7c P/T modifying (incl.
          counters, 613.4c), 7d P/T switching
* 613.7   within a layer/sublayer, effects apply in timestamp order
* 613.8   dependency overrides timestamp order — Depend.lean (sched)
* 611.3a  characteristics are recomputed continuously; nothing is "remembered"

Characteristics (`χ`) and what each effect does are parameters.
-/

namespace CR

inductive Layer where
  | copy | control | text | type | color | ability | ptCDA | ptSet | ptMod | ptSwitch
deriving DecidableEq, Repr

def Layer.rank : Layer → Nat
  | .copy => 1 | .control => 2 | .text => 3 | .type => 4 | .color => 5 | .ability => 6
  | .ptCDA => 7 | .ptSet => 8 | .ptMod => 9 | .ptSwitch => 10

structure CEff (χ : Type) where
  layer : Layer
  ts    : Nat           -- timestamp (613.7)
  ap    : Nat := 0      -- 613.7m (R85, GAPS 351): APNAP key among equal timestamps (controller rank, TsApnap.rank); 0 = none
  pos   : Nat := 0      -- 613.7a tie (reword 78): position of its source text on the object; granted abilities follow printed text
  f     : χ → χ

variable {χ : Type}

/-- 613.1 + 613.7 order: by layer, then by timestamp -/
def before (a b : CEff χ) : Bool :=
  a.layer.rank < b.layer.rank || (a.layer.rank == b.layer.rank &&
    (a.ts < b.ts || (a.ts == b.ts && (a.ap < b.ap || (a.ap == b.ap && a.pos ≤ b.pos)))))

def order (es : List (CEff χ)) : List (CEff χ) := es.mergeSort before

/-- 613.1 / 611.3a: characteristics = base with every effect applied in order -/
def chars (base : χ) (es : List (CEff χ)) : χ := (order es).foldl (fun c e => e.f c) base

/-! ## Theorems -/

theorem before_trans (a b c : CEff χ) (h1 : before a b = true) (h2 : before b c = true) :
    before a c = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  omega

theorem before_total (a b : CEff χ) : before a b = true ∨ before b a = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

/-- R85 (GAPS 351): with distinct timestamps (or no APNAP keys) the order is the old (ts, pos) one -/
theorem before_distinct (a b : CEff χ) (h : a.ts ≠ b.ts) :
    before a b = (a.layer.rank < b.layer.rank || (a.layer.rank == b.layer.rank && a.ts < b.ts)) := by
  have e : (a.ts == b.ts) = false := by simpa using h
  simp only [before, e, Bool.false_and, Bool.or_false]

theorem before_ap_default (a b : CEff χ) (ha : a.ap = b.ap) :
    before a b = (a.layer.rank < b.layer.rank || (a.layer.rank == b.layer.rank &&
      (a.ts < b.ts || (a.ts == b.ts && a.pos ≤ b.pos)))) := by
  simp [before, ha]

/-- 613.7m (R85, GAPS 351): same layer, same timestamp, earlier APNAP key: strictly first -/
theorem before_apnap (a b : CEff χ) (hl : a.layer.rank = b.layer.rank) (ht : a.ts = b.ts)
    (h : a.ap < b.ap) : before a b = true ∧ before b a = false := by
  constructor
  · simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  · simp only [before, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega

/-- every effect is applied exactly once (the ordering is a permutation) -/
theorem order_perm (es : List (CEff χ)) : (order es).Perm es := List.mergeSort_perm _ _

/-- 613.1: an effect in an earlier layer is always applied before one in a later layer,
whatever their timestamps; 613.7: within a layer, earlier timestamp first. -/
theorem order_sorted (es : List (CEff χ)) : (order es).Pairwise (fun a b => before a b = true) :=
  List.pairwise_mergeSort before_trans (fun a b => by rcases before_total a b with h | h <;> simp [h]) es

theorem layer_first (es : List (CEff χ)) (a b : CEff χ) (h : (order es).Pairwise (fun x y => before x y = true))
    (hab : [a, b].Sublist (order es)) (hl : b.layer.rank < a.layer.rank) : False := by
  have := h.sublist hab
  simp [List.pairwise_cons, before] at this
  omega

/-- with no effects, an object has exactly its copiable values (613.1) -/
theorem chars_nil (base : χ) : chars base [] = base := by
  simp [chars, order]


/-! ## 613.7a ties (reword 78) and refinement of literal 613.7 -/

/-- literal 613.1 + 613.7: by layer, then timestamp (ties: undefined; the stable sort keeps list order) -/
def beforeTs (a b : CEff χ) : Bool :=
  a.layer.rank < b.layer.rank || (a.layer.rank == b.layer.rank && a.ts ≤ b.ts)

theorem merge_congr {α : Type} (le le' : α → α → Bool) : ∀ (xs ys : List α),
    (∀ a ∈ xs, ∀ b ∈ ys, le a b = le' a b) → xs.merge ys le = xs.merge ys le'
  | [], ys, _ => by simp
  | x :: xs, [], _ => by simp
  | x :: xs, y :: ys, h => by
    rw [List.cons_merge_cons, List.cons_merge_cons, h x (by simp) y (by simp)]
    split
    · rw [merge_congr le le' xs (y :: ys) (fun a ha b hb => h a (by simp [ha]) b hb)]
    · rw [merge_congr le le' (x :: xs) ys (fun a ha b hb => h a ha b (by simp [hb]))]

/-- sorting depends only on how the comparison acts on the list's own elements -/
theorem mergeSort_congr {α : Type} (le le' : α → α → Bool) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, le a b = le' a b) : l.mergeSort le = l.mergeSort le' := by
  induction l, le using List.mergeSort.induct generalizing le' with
  | case1 => simp
  | case2 => simp
  | case3 a b xs le _ _ _ ih1 ih2 =>
    rw [List.mergeSort.eq_def, List.mergeSort.eq_def (a :: b :: xs) le']
    simp only
    have hs1 : ∀ x ∈ (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.val, x ∈ a :: b :: xs := by
      intro x hx; rw [List.MergeSort.Internal.splitInTwo_fst] at hx; exact List.mem_of_mem_take hx
    have hs2 : ∀ x ∈ (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.val, x ∈ a :: b :: xs := by
      intro x hx; rw [List.MergeSort.Internal.splitInTwo_snd] at hx; exact List.mem_of_mem_drop hx
    rw [← ih1 le' (fun x hx y hy => h x (hs1 x hx) y (hs1 y hy)),
        ← ih2 le' (fun x hx y hy => h x (hs2 x hx) y (hs2 y hy))]
    apply merge_congr
    intro x hx y hy
    exact h x (hs1 x (List.mem_mergeSort.mp hx)) y (hs2 y (List.mem_mergeSort.mp hy))

/-- REFINEMENT 78: wherever literal 613.7 decides (no two same-layer effects tie on timestamp
with different text positions), the tie-aware order is exactly the literal timestamp order -/
theorem order_refines78 (es : List (CEff χ))
    (h : ∀ a ∈ es, ∀ b ∈ es, a.layer.rank = b.layer.rank → a.ts = b.ts → a.ap = b.ap ∧ a.pos = b.pos) :
    order es = es.mergeSort beforeTs := by
  unfold order
  apply mergeSort_congr
  intro a ha b hb
  have hh := h a ha b hb
  rw [Bool.eq_iff_iff]
  simp only [before, beforeTs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases e1 : a.layer.rank = b.layer.rank
  · by_cases e2 : a.ts = b.ts
    · obtain ⟨h1, h2⟩ := hh e1 e2; omega
    · omega
  · omega

theorem chars_refines78 (base : χ) (es : List (CEff χ))
    (h : ∀ a ∈ es, ∀ b ∈ es, a.layer.rank = b.layer.rank → a.ts = b.ts → a.ap = b.ap ∧ a.pos = b.pos) :
    chars base es = (es.mergeSort beforeTs).foldl (fun c e => e.f c) base := by
  unfold chars; rw [order_refines78 es h]

/-- 613.7a tie rule (reword 78): same layer and timestamp, earlier text first -/
theorem tie_text_order (es : List (CEff χ)) (a b : CEff χ)
    (hab : [b, a].Sublist (order es)) (hl : a.layer.rank = b.layer.rank) (ht : a.ts = b.ts)
    (ha : a.ap = b.ap) (hp : a.pos < b.pos) : False := by
  have := (order_sorted es).sublist hab
  simp [List.pairwise_cons, before] at this
  omega

/-- 613.7m (R85, GAPS 351): among effects of one layer stamped simultaneously, the one whose source's
controller is earlier in APNAP order is never applied after the other, whatever the text positions -/
theorem tie_apnap_order (es : List (CEff χ)) (a b : CEff χ)
    (hab : [b, a].Sublist (order es)) (hl : a.layer.rank = b.layer.rank) (ht : a.ts = b.ts)
    (ha : a.ap < b.ap) : False := by
  have := (order_sorted es).sublist hab
  simp [List.pairwise_cons, before] at this
  omega
end CR
