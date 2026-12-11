import CR.LayerStoreAll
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


/-- THEOREM (613.7n in layer 5, in the loop): a colour row from a resolving spell or ability (b, `res`) and a row
from the object's own static ability (a) with the same timestamp: the static row is applied first, the
resolving one last, whatever their order in the store -/
theorem col_static_first (g : Game) (s : SB.Perm) (b a : LayerMap.Row Nat) (hr : lsAll g 5 .color = [b, a])
    (he : colEffs g s = []) (hl : a.layer = b.layer) (ha : a.cda = false) (hb : b.cda = false) (hts : a.ts = b.ts)
    (hra : a.res = false) (hrb : b.res = true) (hta : 0 ≤ a.tgt) (htb : 0 ≤ b.tgt) :
    colNow g s = b.g (a.g (colBase g s)) s.id := by
  unfold colNow; rw [hr, he, LayerMap.static_first _ _ _ b a hl ha hb hts hra hrb hta htb]; rfl
end CR.CovLayerMap
