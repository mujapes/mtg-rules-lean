import CR.LayerStoreAll
import CR.PassIndep
/-!
# Layers 5 and 6 in the loop: 613.3 CDA-first, 613.8 dependency, 604.2 / 604.3 on colNow and kw6

The loop's colour reader `colNow` and keyword reader `kw6` are the general map pass (CR/LayerMap) over the
store's rank-5 / rank-6 rows. All theorems are quantified over every game, object and pair of rows.
-/
namespace CR.CovLayerMap
open CR CR.Gm CR.UNow

/-- the starting map of the colour pass -/
def colBase (g : Game) (s : SB.Perm) : LayerMap.M Nat := fun j => if j == s.id then (l1 g s).color else
  match g.objs.find? (·.p.id == j) with | some x => colOld g (l1 g x.p) | none => 0

def kwBase (g : Game) (o : GO) : LayerMap.M Nat := fun j => if j == o.p.id then (l1 g o.p).kw else
  match g.objs.find? (·.p.id == j) with | some x => kwPre g x | none => 0

/-- THEOREM (613.3 in layer 5, on the one pass): a characteristic-defining colour row is applied before a
non-CDA one, even when the CDA row is newer -/
theorem col_cda_first (g : Game) (s : SB.Perm) (n c : URow) (hr : uRows g = [n, c]) (he : uOwn g (goOf g s) = [])
    (hl : n.layer = c.layer) (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    colNow g s = (n.g (c.g (uBase g.tbase g (goOf g s))) s.id).col := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_cda_first _ _ n c hl hn hc hts]

/-- THEOREM (613.8 in layer 5, on the one pass): an older colour row b that applies to objects chosen by their
current value depends on a newer row a that changes which objects that is (and not the other way round): a is
applied first, b applies to the result -/
theorem col_dep_first (g : Game) (s : SB.Perm) (b a : URow) (hr : uRows g = [b, a]) (he : uOwn g (goOf g s) = [])
    (hl : b.layer = a.layer) (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ objIds g, b.hits (uBase g.tbase g (goOf g s)) j ≠ b.hits (a.g (uBase g.tbase g (goOf g s))) j)
    (hi : ∀ j ∈ objIds g, a.hits (b.g (uBase g.tbase g (goOf g s))) j = a.hits (uBase g.tbase g (goOf g s)) j)
    (hia : a.alive (b.g (uBase g.tbase g (goOf g s))) = a.alive (uBase g.tbase g (goOf g s))) :
    colNow g s = (b.g (a.g (uBase g.tbase g (goOf g s))) s.id).col := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_dep_first _ _ b a hl hb ha hts hd hi hia]

/-- THEOREM (613.3 in layer 6, on the one pass) -/
theorem kw_cda_first (g : Game) (o : GO) (n c : URow) (hr : uRows g = [n, c]) (he : uOwn g o = [])
    (hl : n.layer = c.layer) (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts)
    (clear : keywordBanMask g o.p.id = 0) :
    kw6 g o = (n.g (c.g (uBase g.tbase g o)) o.p.id).kw := by
  rw [kw6_eq g o clear, uNow_store _ _ _ he, hr, uPass_cda_first _ _ n c hl hn hc hts]

/-- THEOREM (613.8 in layer 6, on the one pass): "creatures with flying have X" (older) waits for an effect
granting flying (newer) and then applies to its result -/
theorem kw_dep_first (g : Game) (o : GO) (b a : URow) (hr : uRows g = [b, a]) (he : uOwn g o = [])
    (hl : b.layer = a.layer) (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ objIds g, b.hits (uBase g.tbase g o) j ≠ b.hits (a.g (uBase g.tbase g o)) j)
    (hi : ∀ j ∈ objIds g, a.hits (b.g (uBase g.tbase g o)) j = a.hits (uBase g.tbase g o) j)
    (hia : a.alive (b.g (uBase g.tbase g o)) = a.alive (uBase g.tbase g o))
    (clear : keywordBanMask g o.p.id = 0) :
    kw6 g o = (b.g (a.g (uBase g.tbase g o)) o.p.id).kw := by
  rw [kw6_eq g o clear, uNow_store _ _ _ he, hr, uPass_dep_first _ _ b a hl hb ha hts hd hi hia]

/-- THEOREM (604.2 for colour rows, on the one pass): a row that is not alive on the pass's start (a static
ability whose source is off the battlefield) does nothing: the colour is the layer-1 colour -/
theorem col_static_off_bf (g : Game) (s : SB.Perm) (r : URow) (hr : uRows g = [r]) (he : uOwn g (goOf g s) = [])
    (ha : r.alive (uBase g.tbase g (goOf g s)) = false) : colNow g s = (l1 g s).color := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_one]
  simp [URow.g, ha, uBase, cvOf, goOf_p]

/-- THEOREM (604.3 for colour rows, on the one pass): an object's own characteristic-defining colour row applies
in every zone: with no other effect, its colour is the CDA's value on its layer-1 value -/
theorem col_cda_every_zone (g : Game) (s : SB.Perm) (r : URow) (hr : uRows g = [r]) (he : uOwn g (goOf g s) = [])
    (ha : r.alive (uBase g.tbase g (goOf g s)) = true) (ht : r.tgt = (s.id : Int)) :
    colNow g s = (r.f (cvOf g.tbase g (goOf g s))).col := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_one]
  simp [URow.g, URow.hits, ha, ht, uBase, goOf_p]

theorem lsAll_layer (g : Game) (rk : Nat) (L : Layer) (r : LayerMap.Row Nat) (h : r ∈ lsAll g rk L) : r.layer = L := by
  unfold lsAll at h
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 h
  unfold lsRowN at hx
  split at hx
  · split at hx
    · cases hx; rfl
    · cases hx
  · split at hx
    · cases hx; rfl
    · cases hx
  · cases hx

/-- 613.7 sort lemma (stable sort, uniqueness): a list c of (effect, input position) pairs that is a permutation of
the indexed input and is in 613.7 order with ties broken by input position IS the 613.7 order of the input -/
theorem order_eq_of {χ : Type} (l : List (CEff χ)) (c : List (CEff χ × Nat)) (hp : c.Perm l.zipIdx)
    (hs : c.Pairwise (fun x y => List.zipIdxLE before x y = true)) : order l = c.map (·.1) := by
  have tr : ∀ a b c : CEff χ, before a b = true → before b c = true → before a c = true := before_trans
  have to : ∀ a b : CEff χ, (before a b || before b a) = true := fun a b => by
    rcases before_total a b with h | h <;> simp [h]
  unfold order; rw [← List.mergeSort_zipIdx]; congr 1
  apply List.Perm.eq_of_pairwise (le := fun x y => List.zipIdxLE before x y = true)
  · rintro ⟨x, i⟩ ⟨y, j⟩ hx hy h1 h2
    rw [List.mem_mergeSort] at hx
    have hy' := hp.subset hy
    have hij : i = j := by
      simp only [List.zipIdxLE] at h1 h2
      by_cases b1 : before x y = true <;> by_cases b2 : before y x = true <;> simp [b1, b2] at h1 h2 <;> omega
    subst hij
    have ex := List.mem_zipIdx' hx; have ey := List.mem_zipIdx' hy'
    rw [ex.2, ey.2]
  · exact List.pairwise_mergeSort (List.zipIdxLE_trans tr) (List.zipIdxLE_total to) _
  · exact hs
  · exact (List.mergeSort_perm _ _).trans hp.symm

/-- the canonical candidate for colNow with two fixed-target rows (b, a) of one layer and timestamp, a static,
b resolving: own effects first in input order, then a, then b -/
theorem order_static_first {χ : Type} (P : List (CEff χ)) (eb ea : CEff χ)
    (hP : ∀ p ∈ P, ∀ q ∈ P, before p q = true)
    (hPQ : ∀ p ∈ P, before p eb = true ∧ before eb p = false ∧ before p ea = true ∧ before ea p = false)
    (hab : before ea eb = true) (hba : before eb ea = false) :
    order (P ++ [eb, ea]) = P ++ [ea, eb] := by
  have hz : (P ++ [eb, ea]).zipIdx = P.zipIdx ++ [(eb, P.length), (ea, P.length + 1)] := by
    rw [List.zipIdx_append]; simp
  have hm : (P.zipIdx ++ [(ea, P.length + 1), (eb, P.length)]).map (·.1) = P ++ [ea, eb] := by
    simp [List.map_append, List.zipIdx_map_fst]
  rw [← hm]
  apply order_eq_of
  · rw [hz]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_zipIdx] at hi hj
      simp only [List.getElem_zipIdx, List.zipIdxLE]
      have h1 := hP P[i] (List.getElem_mem hi) P[j] (List.getElem_mem hj)
      have h2 := hP P[j] (List.getElem_mem hj) P[i] (List.getElem_mem hi)
      simp [h1, h2]; omega
    · simp [List.zipIdxLE, hab, hba]
    · intro x hx y hy
      obtain ⟨x1, x2⟩ := x
      have hm1 : x1 ∈ P := by have := List.mem_zipIdx' hx; rw [this.2]; exact List.getElem_mem _
      have h := hPQ _ hm1
      simp at hy; rcases hy with rfl | rfl <;> simp [List.zipIdxLE, h]
/-- THEOREM (613.7n in layer 5, on the one pass): a colour row from a resolving spell or ability (b, `res`) and a
row from a static ability (a) with the same timestamp, both on fixed objects: the static row is applied first and
the resolving one last, whatever their order in the store -/
theorem col_static_first (g : Game) (s : SB.Perm) (b a : URow) (hr : uRows g = [b, a]) (he : uOwn g (goOf g s) = [])
    (hl : a.layer = b.layer) (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts = b.ts)
    (hra : a.res = false) (hrb : b.res = true) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt)
    (hal : ∀ m, a.alive m = a.alive (uBase g.tbase g (goOf g s)))
    (hbl : ∀ m, b.alive m = b.alive (uBase g.tbase g (goOf g s))) :
    colNow g s = (b.g (a.g (uBase g.tbase g (goOf g s))) s.id).col := by
  unfold colNow; rw [uNow_store _ _ _ he, hr, uPass_static_first _ _ b a hl ha hb hts hra hrb hta htb hal hbl]
end CR.CovLayerMap
