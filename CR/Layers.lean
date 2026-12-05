/-!
# CR 613 — Interaction of continuous effects (layers)

* 613.1   an object's characteristics are found by starting from its copiable values
          (base) and applying continuous effects in layer order:
          1 copy, 2 control, 3 text, 4 type, 5 color, 6 ability,
          7a characteristic-defining P/T, 7b P/T setting, 7c P/T modifying (incl.
          counters, 613.4c), 7d P/T switching
* 613.7   within a layer/sublayer, effects apply in timestamp order
* 613.8   dependency overrides timestamp order — NOT YET (listed in HOLES-FILLED.md as open)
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
  f     : χ → χ

variable {χ : Type}

/-- 613.1 + 613.7 order: by layer, then by timestamp -/
def before (a b : CEff χ) : Bool :=
  a.layer.rank < b.layer.rank || (a.layer.rank == b.layer.rank && a.ts ≤ b.ts)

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

end CR
