/-!
# 601.2f/h total cost = mana + non-mana actions; payment all-or-nothing
Actions: tap/sacrifice/discard/exile-from-zone/pay-life/etc, abstracted as `pay : S → Option S`
(none = unpayable now). 601.2h: first the costs without random elements / library-to-public
moves, then the rest; partial payments not allowed: on any failure the state is unchanged.
-/
namespace CR.CostActs

structure Act (S : Type) where
  pay : S → Option S
  late : Bool     -- random element or moves cards from library to a public zone

def order {S} (as : List (Act S)) : List (Act S) := as.filter (!·.late) ++ as.filter (·.late)

def payAll {S} : List (Act S) → S → Option S
  | [], s => some s
  | a :: as, s => (a.pay s).bind (payAll as)

/-- attempt: success = new state; failure = state unchanged (no partial payment) -/
def attempt {S} (as : List (Act S)) (s : S) : S × Bool :=
  match payAll (order as) s with
  | some s' => (s', true)
  | none => (s, false)

theorem fail_unchanged {S} (as : List (Act S)) (s : S) (h : payAll (order as) s = none) :
    attempt as s = (s, false) := by simp [attempt, h]

/-- 601.2h: no late cost is paid before an early one -/
theorem early_first {S} (as : List (Act S)) :
    ∀ i j (hi : i < (order as).length) (hj : j < (order as).length), i < j →
      (order as)[i].late = true → (order as)[j].late = true := by
  intro i j hi hj hij hl
  simp only [order] at hi hj hl ⊢
  rw [List.getElem_append] at hl ⊢
  split at hl
  · next h => have := List.mem_filter.mp (List.getElem_mem h); simp_all
  · split
    · omega
    · next h => exact (List.mem_filter.mp (List.getElem_mem _)).2

/-- one unpayable action makes the whole cost unpayable -/
theorem one_unpayable {S} (a : Act S) (as bs : List (Act S)) (s : S) (h : ∀ t, a.pay t = none) :
    payAll (bs ++ a :: as) s = none := by
  induction bs generalizing s with
  | nil => simp [payAll, h]
  | cons b bs ih => simp only [List.cons_append, payAll]; cases b.pay s <;> simp [ih]
end CR.CostActs
