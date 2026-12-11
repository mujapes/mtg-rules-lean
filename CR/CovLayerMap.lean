import CR.LayerStoreAll
import CR.PassIndep
/-!
# Layers 5 and 6 in the loop: 613.3 CDA-first, 613.8 dependency, 604.2 / 604.3 on colNow and kw6

The loop's colour reader `colNow` and keyword reader `kw6` are the general map pass (CR/LayerMap) over the
store's rank-5 / rank-6 rows. All theorems are quantified over every game, object and pair of rows.
-/
namespace CR.CovLayerMap
open CR CR.Gm

/-- the starting map of the colour pass -/
def colBase (g : Game) (s : SB.Perm) : LayerMap.M Nat := fun j => if j == s.id then (l1 g s).color else
  match g.objs.find? (·.p.id == j) with | some x => colOld g (l1 g x.p) | none => 0

def kwBase (g : Game) (o : GO) : LayerMap.M Nat := fun j => if j == o.p.id then (l1 g o.p).kw else
  match g.objs.find? (·.p.id == j) with | some x => kwPre g x | none => 0

/-- THEOREM (613.3 in layer 5, in the loop): a characteristic-defining colour row is applied before a
non-CDA one, even when the CDA row is newer -/
theorem col_cda_first (g : Game) (s : SB.Perm) (n c : LayerMap.Row Nat) (hr : lsAll g 5 .color = [n, c])
    (he : colEffs g s = []) (hl : n.layer = c.layer) (hn : n.cda = false) (hc : c.cda = true) (hts : n.ts < c.ts) :
    colNow g s = n.g (c.g (colBase g s)) s.id := by
  unfold colNow; rw [hr, he, LayerMap.cda_first _ _ _ n c hl hn hc hts]; rfl

/-- THEOREM (613.8 in layer 5, in the loop): an older colour row b that applies to "objects of colour X"
depends on a newer row a that changes which objects have colour X (and not the other way round): a is
applied first, b applies to the result -/
theorem col_dep_first (g : Game) (s : SB.Perm) (b a : LayerMap.Row Nat) (hr : lsAll g 5 .color = [b, a])
    (he : colEffs g s = []) (hl : b.layer = a.layer) (hb : b.cda = false) (ha : a.cda = false) (hts : b.ts < a.ts)
    (hd : ∃ j ∈ objIds g, b.hits (colBase g s) j ≠ b.hits (a.g (colBase g s)) j)
    (hi : ∀ j ∈ objIds g, a.hits (b.g (colBase g s)) j = a.hits (colBase g s) j) :
    colNow g s = b.g (a.g (colBase g s)) s.id := by
  unfold colNow; rw [hr, he]; exact congrFun (LayerMap.dep_first _ _ _ b a hl hb ha hts hd hi) s.id

/-- THEOREM (613.3 in layer 6, in the loop) -/
theorem kw_cda_first (g : Game) (o : GO) (n c : LayerMap.Row Nat) (hr : lsAll g 6 .ability = [n, c])
    (he : desEff o ++ kwEffsOf g o = []) (hl : n.layer = c.layer) (hn : n.cda = false) (hc : c.cda = true)
    (hts : n.ts < c.ts) : kw6 g o = n.g (c.g (kwBase g o)) o.p.id := by
  rw [kw6_eq, hr, he, LayerMap.cda_first _ _ _ n c hl hn hc hts]; rfl

/-- THEOREM (613.8 in layer 6, in the loop): "creatures with flying have X" (older) waits for an effect
granting flying (newer) and then applies to its result -/
theorem kw_dep_first (g : Game) (o : GO) (b a : LayerMap.Row Nat) (hr : lsAll g 6 .ability = [b, a])
    (he : desEff o ++ kwEffsOf g o = []) (hl : b.layer = a.layer) (hb : b.cda = false) (ha : a.cda = false)
    (hts : b.ts < a.ts)
    (hd : ∃ j ∈ objIds g, b.hits (kwBase g o) j ≠ b.hits (a.g (kwBase g o)) j)
    (hi : ∀ j ∈ objIds g, a.hits (b.g (kwBase g o)) j = a.hits (kwBase g o) j) :
    kw6 g o = b.g (a.g (kwBase g o)) o.p.id := by
  rw [kw6_eq, hr, he]; exact congrFun (LayerMap.dep_first _ _ _ b a hl hb ha hts hd hi) o.p.id

/-- THEOREM (604.2 for colour rows): a non-CDA colour row whose source is not on the battlefield does
nothing (the static ability does not function) -/
theorem col_static_off_bf (g : Game) (s : SB.Perm) (r : LayerMap.Row Nat) (hr : lsAll g 5 .color = [r])
    (he : colEffs g s = []) (ha : r.alive = false) : colNow g s = (l1 g s).color := by
  unfold colNow; rw [hr, he, LayerMap.pass_one]; simp [LayerMap.Row.g, ha]

/-- THEOREM (604.3 for colour rows): an object's own characteristic-defining colour row applies in every
zone: with no other colour effect, its colour is the CDA's value -/
theorem col_cda_every_zone (g : Game) (s : SB.Perm) (r : LayerMap.Row Nat) (hr : lsAll g 5 .color = [r])
    (he : colEffs g s = []) (ha : r.alive = true) (ht : r.tgt = (s.id : Int)) :
    colNow g s = r.f (l1 g s).color := by
  unfold colNow; rw [hr, he, LayerMap.pass_one]; simp [LayerMap.Row.g, LayerMap.Row.hits, ha, ht]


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
/-- THEOREM (613.7n in layer 5, in the loop, unguarded since 12-11 late): a colour row from a resolving spell or
ability (b, `res`) and a row from a static ability (a) with the same timestamp, both on fixed objects: after the
object's own colour effects (Game.ceffs, in their order), the static row is applied first and the resolving one
last, whatever their order in the store -/
theorem col_static_first (g : Game) (s : SB.Perm) (b a : LayerMap.Row Nat) (hr : lsAll g 5 .color = [b, a])
    (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts = b.ts)
    (hra : a.res = false) (hrb : b.res = true) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt) :
    colNow g s = b.g (a.g (((colEffs g s).map (LayerMap.lift s.id)).foldl (fun c e => e.f c) (colBase g s))) s.id := by
  have hla : a.layer = .color := lsAll_layer g 5 .color a (by rw [hr]; simp)
  have hlb : b.layer = .color := lsAll_layer g 5 .color b (by rw [hr]; simp)
  have hpre : ∀ e ∈ colEffs g s, e.layer = .color ∧ e.ts = 0 ∧ e.ap = 0 ∧ e.pos = 0 := by
    intro e he; unfold colEffs at he; obtain ⟨x, _, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, rfl, rfl, rfl⟩
  unfold colNow; rw [hr]
  rw [PassIndep.pass_indep _ _ _ _ _ .color (fun e he => (hpre e he).1)
    (fun r hr' => by simp at hr'; rcases hr' with rfl | rfl <;> assumption)
    (fun r hr' => by simp at hr'; rcases hr' with rfl | rfl <;> assumption)
    (fun m e o => by
      unfold LayerMap.depR
      cases hk : LayerMap.rowOf [b, a] e with
      | none => rfl
      | some r =>
        have hm : r = b ∨ r = a := by
          unfold LayerMap.rowOf at hk; split at hk
          · have := List.mem_of_getElem? hk; simpa using this
          · cases hk
        rcases hm with rfl | rfl <;> simp [LayerMap.Row.hits, hta, htb])]
  rw [LayerMap.ces_two]
  have hP : ∀ e ∈ (colEffs g s).map (LayerMap.lift s.id), e.layer = .color ∧ e.ts = 0 ∧ e.ap = 0 ∧ e.pos = 0 := by
    intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact hpre x hx
  rw [order_static_first _ (LayerMap.Row.ce 0 b) (LayerMap.Row.ce 1 a)
    (fun p hp q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp; obtain ⟨k1, k2, k3, k4⟩ := hP q hq
      simp [before, h1, h2, h3, h4, k1, k2, k3, k4])
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hP p hp
      simp [before, LayerMap.Row.ce, LayerMap.rowKey, h1, h2, h3, h4, hla, hlb, hra, hrb]
      omega)
    (by simp [before, LayerMap.Row.ce, hla, hlb, hts, hra, hrb])
    (by simp [before, LayerMap.Row.ce, hla, hlb, hts, hra, hrb])]
  rw [List.foldl_append]; rfl
end CR.CovLayerMap
