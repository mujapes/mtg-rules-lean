import CR.LayerPass
/-!
# The general layer pass over ALL objects at once (613.1-613.3, 613.7, 613.8) for one characteristic

`LayerPass.charPass` works on any characteristic type. A layer-5/6/3 effect may apply to "every object
with property P", read on the CURRENT characteristics, so 613.8 dependency needs the characteristic of
every object: the pass runs on the map `M α = Nat → α` (object id -> value).

* `lift i e`   an object's own (pre-store) effect, acting on entry i only (timestamp/ap/pos kept)
* `Row`        a store row: layer, target (an id, or every object in `scope` whose current value passes
               `need`), timestamp, CDA flag, existence (`alive`, 604.2/604.3), the change `f`
* `pass`       charPass with real CDA-first (`cdaR`) and real dependency (`depR`: applying o changes
               what e applies to, 613.8a(b)) over the lifted effects of the object read + the rows
Bridges: `pass_nil` (no rows: the old per-object fold `chars`); `pass_layer` (one layer only).
Store effects are told apart from the object's own effects by `pos ≥ rowKey` (the row index follows).
-/
namespace CR.LayerMap
open CR
variable {α : Type}

abbrev M (α : Type) := Nat → α

def lift (i : Nat) (e : CEff α) : CEff (M α) :=
  ⟨e.layer, e.ts, e.ap, e.pos, fun m j => if j == i then e.f (m j) else m j⟩

structure Row (α : Type) where
  layer : Layer
  tgt : Int
  ts : Nat
  cda : Bool
  alive : Bool
  scope : Nat → Bool
  need : α → Bool
  f : α → α

def rowKey : Nat := 1000000

def Row.hits (r : Row α) (m : M α) (i : Nat) : Bool :=
  if 0 ≤ r.tgt then i == r.tgt.toNat else r.scope i && r.need (m i)

def Row.g (r : Row α) (m : M α) : M α := fun j => if r.alive && r.hits m j then r.f (m j) else m j

def Row.ce (k : Nat) (r : Row α) : CEff (M α) := ⟨r.layer, r.ts, 0, rowKey + k, r.g⟩

def rowOf (rs : List (Row α)) (e : CEff (M α)) : Option (Row α) :=
  if rowKey ≤ e.pos then rs[e.pos - rowKey]? else none

/-- 613.8a(b): e depends on o when applying o changes what e applies to (over the ids `ids`) -/
def depR (ids : List Nat) (rs : List (Row α)) (m : M α) (e o : CEff (M α)) : Bool :=
  match rowOf rs e with
  | some r => ids.any fun i => r.hits m i != r.hits (o.f m) i
  | none => false

/-- 613.3: e comes from a characteristic-defining ability -/
def cdaR (rs : List (Row α)) (e : CEff (M α)) : Bool := (rowOf rs e).any (·.cda)

def ces (rs : List (Row α)) : List (CEff (M α)) := (List.range rs.length).zipWith (fun k r => Row.ce k r) rs

def pass (ids : List Nat) (base : M α) (i : Nat) (pre : List (CEff α)) (rs : List (Row α)) : M α :=
  LayerPass.charPass (depR ids rs) (cdaR rs) base (order (pre.map (lift i) ++ ces rs))

/-! ## Bridges -/

theorem fold_lift (i : Nat) : ∀ (l : List (CEff α)) (m : M α),
    (l.map (lift i)).foldl (fun c e => e.f c) m i = l.foldl (fun c e => e.f c) (m i)
  | [], _ => rfl
  | e :: l, m => by
    simp only [List.map_cons, List.foldl_cons]; rw [fold_lift i l]; simp [lift]

theorem order_lift (i : Nat) (l : List (CEff α)) : order (l.map (lift i)) = (order l).map (lift i) := by
  unfold order; rw [List.map_mergeSort]; intro a _ b _; rfl

theorem depR_nil (ids : List Nat) : depR ids ([] : List (Row α)) = LayerPass.noDep := by
  funext m e o; simp [depR, rowOf, LayerPass.noDep]

theorem cdaR_nil : cdaR ([] : List (Row α)) = LayerPass.noCDA := by
  funext e; simp [cdaR, rowOf, LayerPass.noCDA]

/-- BRIDGE: with no store rows the pass at the object read is the old fold of its own effects -/
theorem pass_nil (ids : List Nat) (base : M α) (i : Nat) (pre : List (CEff α)) :
    pass ids base i pre [] i = chars (base i) pre := by
  unfold pass; rw [depR_nil, cdaR_nil]
  simp only [ces, List.length_nil, List.range_zero, List.zipWith_nil_left, List.append_nil]
  rw [LayerPass.charPass_order, chars, order_lift, fold_lift]; rfl

/-! ## One layer -/

theorem stepL_skip (dep : α → CEff α → CEff α → Bool) (isCDA) (es : List (CEff α)) (c : α) (r : Nat)
    (h : ∀ e ∈ es, e.layer.rank ≠ r) : LayerPass.stepL dep isCDA es c r = c := by
  unfold LayerPass.stepL
  rw [List.filter_eq_nil_iff.2 (fun e he => by simpa using h e he)]; rfl

theorem fold_skip {β : Type} (f : β → Nat → β) (k : Nat) (hf : ∀ x r, r ≠ k → f x r = x) :
    ∀ (l : List Nat) (c : β), k ∉ l → l.foldl f c = c
  | [], _, _ => rfl
  | a :: t, c, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, hf c a (Ne.symm h.1)]; exact fold_skip f k hf t c h.2

theorem fold_once {β : Type} (f : β → Nat → β) (k : Nat) (hf : ∀ x r, r ≠ k → f x r = x) :
    ∀ (l : List Nat) (c : β), l.Nodup → k ∈ l → l.foldl f c = f c k
  | [], _, _, h => absurd h (List.not_mem_nil)
  | a :: t, c, hn, h => by
    rw [List.foldl_cons]; rw [List.nodup_cons] at hn
    by_cases ha : a = k
    · subst ha; exact fold_skip f a hf t _ hn.1
    · rw [hf c a ha]; exact fold_once f k hf t c hn.2 (by simpa [Ne.symm ha] using h)

/-- a store whose effects all sit in one layer: the pass is that layer alone (CDA group, then the rest) -/
theorem charPass_one (dep : α → CEff α → CEff α → Bool) (isCDA) (es : List (CEff α)) (c : α) (L : Layer)
    (h : ∀ e ∈ es, e.layer = L) : LayerPass.charPass dep isCDA c es =
      LayerPass.grp (LayerPass.depA dep isCDA) (LayerPass.grp (LayerPass.depA dep isCDA) c (es.filter isCDA)) (es.filter (! isCDA ·)) := by
  have sk : ∀ c r, r ≠ L.rank → LayerPass.stepL dep isCDA es c r = c := fun c r hr =>
    stepL_skip dep isCDA es c r (fun e he => by rw [h e he]; exact Ne.symm hr)
  have hL : es.filter (·.layer.rank == L.rank) = es := List.filter_eq_self.2 (fun e he => by rw [h e he]; simp)
  unfold LayerPass.charPass
  rw [fold_once _ L.rank sk _ c List.nodup_range' (by have := LayerPass.rank_range L; simp; omega)]
  unfold LayerPass.stepL; rw [hL]
/-! ## 613.3 and 613.8 over the map (rows only, all in layer L) -/

theorem ces_two (a b : Row α) : ces [a, b] = [Row.ce 0 a, Row.ce 1 b] := rfl
theorem ces_one (a : Row α) : ces [a] = [Row.ce 0 a] := rfl

theorem rowOf_0 (a b : Row α) : rowOf [a, b] (Row.ce 0 a) = some a := by simp [rowOf, Row.ce]
theorem rowOf_1 (a b : Row α) : rowOf [a, b] (Row.ce 1 b) = some b := by simp [rowOf, Row.ce]

theorem before_ce (a b : Row α) (h : a.layer = b.layer) (hts : a.ts < b.ts) :
    before (Row.ce 1 b) (Row.ce 0 a) = false := by
  simp [before, Row.ce, h]; omega

/-- one row: it is simply applied -/
theorem pass_one (ids : List Nat) (base : M α) (i : Nat) (r : Row α) :
    pass ids base i [] [r] = r.g base := by
  unfold pass; simp only [List.map_nil, List.nil_append, ces_one]
  have ho : order [Row.ce 0 r] = [Row.ce 0 r] := by simp [order]
  rw [ho, charPass_one _ _ _ _ r.layer (by simp [Row.ce])]
  cases hc : r.cda
  · have h1 : [Row.ce 0 r].filter (cdaR [r]) = [] := by simp [cdaR, rowOf, Row.ce, hc]
    have h2 : [Row.ce 0 r].filter (fun e => !cdaR [r] e) = [Row.ce 0 r] := by simp [cdaR, rowOf, Row.ce, hc]
    rw [h1, h2]; rfl
  · have h1 : [Row.ce 0 r].filter (cdaR [r]) = [Row.ce 0 r] := by simp [cdaR, rowOf, Row.ce, hc]
    have h2 : [Row.ce 0 r].filter (fun e => !cdaR [r] e) = [] := by simp [cdaR, rowOf, Row.ce, hc]
    rw [h1, h2]; rfl

theorem order_two (a b : CEff (M α)) (h : before a b = true) : order [a, b] = [a, b] := by
  unfold order; apply List.mergeSort_of_pairwise; simp [h]

/-- THEOREM (613.3, every characteristic on the map pass): in one layer a CDA row is applied before a
non-CDA row even when the CDA row is NEWER -/
theorem cda_first (ids : List Nat) (base : M α) (i : Nat) (n c : Row α) (hl : n.layer = c.layer)
    (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    pass ids base i [] [n, c] = n.g (c.g base) := by
  unfold pass; simp only [List.map_nil, List.nil_append, ces_two]
  rw [order_two _ _ (by simp [before, Row.ce, hl, hts])]
  rw [charPass_one _ _ _ _ n.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [Row.ce, hl])]
  have h1 : [Row.ce 0 n, Row.ce 1 c].filter (cdaR [n, c]) = [Row.ce 1 c] := by
    simp [cdaR, rowOf_0, rowOf_1, hn, hc]
  have h2 : [Row.ce 0 n, Row.ce 1 c].filter (fun e => !cdaR [n, c] e) = [Row.ce 0 n] := by
    simp [cdaR, rowOf_0, rowOf_1, hn, hc]
  rw [h1, h2]; rfl

/-- THEOREM (613.8a-b, every characteristic on the map pass): b (older) applies to objects chosen by
their current value, and a changes which objects that is, while b does not change what a applies to:
b depends on a, so a is applied FIRST and b is applied to the result, whatever the timestamps -/
theorem dep_first (ids : List Nat) (base : M α) (i : Nat) (b a : Row α) (hl : b.layer = a.layer)
    (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ ids, b.hits base j ≠ b.hits (a.g base) j)
    (hi : ∀ j ∈ ids, a.hits (b.g base) j = a.hits base j) :
    pass ids base i [] [b, a] = b.g (a.g base) := by
  unfold pass; simp only [List.map_nil, List.nil_append, ces_two]
  rw [order_two _ _ (by simp [before, Row.ce, hl, hts])]
  rw [charPass_one _ _ _ _ b.layer (by intro e he; simp at he; rcases he with rfl | rfl <;> simp [Row.ce, hl])]
  have h1 : [Row.ce 0 b, Row.ce 1 a].filter (cdaR [b, a]) = [] := by simp [cdaR, rowOf_0, rowOf_1, hb, ha]
  have h2 : [Row.ce 0 b, Row.ce 1 a].filter (fun e => !cdaR [b, a] e) = [Row.ce 0 b, Row.ce 1 a] := by
    simp [cdaR, rowOf_0, rowOf_1, hb, ha]
  rw [h1, h2]
  show LayerPass.grp _ base _ = _
  generalize hD : LayerPass.depA (depR ids [b, a]) (cdaR [b, a]) = D
  have dab : D base (Row.ce 1 a) (Row.ce 0 b) = false := by
    subst hD
    have hany : (ids.any fun j => a.hits base j != a.hits ((Row.ce 0 b).f base) j) = false := by
      simp only [List.any_eq_false]; intro j hj; simp [Row.ce, hi j hj]
    simp [LayerPass.depA, depR, rowOf_1, hany]
  have dba : D base (Row.ce 0 b) (Row.ce 1 a) = true := by
    subst hD
    obtain ⟨j, hj, hne⟩ := hd
    have hany : (ids.any fun j => b.hits base j != b.hits ((Row.ce 1 a).f base) j) = true :=
      List.any_eq_true.2 ⟨j, hj, by simpa [Row.ce] using hne⟩
    simp only [LayerPass.depA, depR, cdaR, rowOf_0, rowOf_1, hany, ha, hb, Option.any_some, Bool.and_true]
    simp [Row.ce, hl]
  have ra : ready D base [Row.ce 0 b, Row.ce 1 a] (Row.ce 1 a) = true := by
    simp only [ready, List.any_cons, List.any_nil, dab, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false]
  have rb : ready D base [Row.ce 0 b, Row.ce 1 a] (Row.ce 0 b) = false := by
    have hne : ((Row.ce 1 a).ts != (Row.ce 0 b).ts) = true := by simp [Row.ce]; omega
    simp only [ready, List.any_cons, List.any_nil, dba, hne, bne_self_eq_false, Bool.false_and, Bool.and_true, Bool.false_or, Bool.or_false, Bool.not_true]
  have bt : better D base [Row.ce 0 b, Row.ce 1 a] (Row.ce 0 b) (Row.ce 1 a) = false := by
    simp [better, depRank, ra, rb]; split <;> simp
  show (sched D 2 base [Row.ce 0 b, Row.ce 1 a]).1 = _
  simp only [sched, takeBest, bt, Bool.false_eq_true, ite_false]
  rfl

end CR.LayerMap
