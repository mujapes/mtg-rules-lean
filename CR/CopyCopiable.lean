import CR.LayerStore
import CR.LayerType
/-!
# 707.2 / 613.2 copiable values as the base of the loop's type and P/T readers

A copy (written into the record by a copy effect, or a rank-1 store row) wears the source's COPIABLE values:
`Gm.l1k` = layer 1 over records with the layer-4/7 results erased (`erP`), so the source's computed types and
P/T (and its other effects) are never copied; the printed P/T travels as a key (`Perm.pk`, the object whose printed
P/T it is) or a set value (`Perm.cpt`: face-down profile, a copy exception). The loop's P/T rule `ptStore` starts
layer 7 from `ptB` (that key or value), its type rule `tyG` from `keyT` (name / token types of l1k).
-/
namespace CR.CopyCopiable
open CR CR.Gm CR.LayerStore

/-- 707.2/613.2: a copy whose copiable values carry the key k starts layer 7 from k's PRINTED P/T -/
theorem ptB_copy (base : Nat → Int × Int) (g : Game) (o : GO) (k : Nat) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (hc : (l1k g o).cpt = none) (hk : (l1k g o).pk = some k) : ptB base g o.p.id = base k := by
  unfold ptB; rw [hf]; simp [hc, hk]

/-- 707.9b/613.2b: a set P/T among the copiable values (copy exception, face-down profile) is the layer-7 base -/
theorem ptB_set (base : Nat → Int × Int) (g : Game) (o : GO) (v : Int × Int) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (hc : (l1k g o).cpt = some v) : ptB base g o.p.id = v := by
  unfold ptB; rw [hf]; simp [hc]

/-- 613.2b/708.2a: a face-down object's copiable P/T is its face-down profile -/
theorem l1k_down_cpt (g : Game) (o : GO) (e) (he : g.down.find? (·.1 == o.p.id) = some e) :
    (l1k g o).cpt = some e.2.1 := by
  have hd : g.down.any (·.1 == o.p.id) = true := by
    rw [List.any_eq_true]; have := List.find?_some he; exact ⟨e, List.mem_of_find?_eq_some he, this⟩
  unfold l1k l1
  simp only [l1Hit, show (erG g).down = g.down from rfl, show (erP o.p).id = o.p.id from rfl, hd, Bool.or_true, if_true]
  split <;> simp [fdP, show (erG g).down = g.down from rfl, he]

/-- 613.2b on the loop's P/T rule: a face-down permanent's layer-7 base is the profile P/T (the face-down P/T is
a layer-1 value, not a path of its own) -/
theorem ptB_down (base : Nat → Int × Int) (g : Game) (o : GO) (e) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (he : g.down.find? (·.1 == o.p.id) = some e) : ptB base g o.p.id = e.2.1 :=
  ptB_set base g o _ hf (l1k_down_cpt g o e he)

/-- 707.2 (not copiable: other effects, counters' results): the layer-7 base of every object ignores every P/T
any object's record holds (a copy of a pumped creature starts from the source's printed P/T) -/
theorem ptB_ignores_pt (base : Nat → Int × Int) (q) (g : Game) : ptB base (Gm.setPT q g) = ptB base g :=
  ptB_setPT base q g

/-- 707.2: the loop's P/T rule starts layer 7 from the copiable base -/
theorem ptStore_from_l1 (base sab) (g : Game) (o : GO) : ptStore base sab g o = PTDepend.ptD (ptB base g) sab (dsAll g) g o := rfl

/-- 707.2: the loop's type rule reads the copiable name and token types (layer 1), nothing a type effect wrote -/
theorem keyT_copiable (g : Game) (o : GO) : (keyT g o).p.name = (l1k g o).name ∧ (keyT g o).p.tyP = (l1k g o).tyP := ⟨rfl, rfl⟩

/-- 707.2: types a layer-4 effect wrote into any record are not copiable: layer 1 ignores them -/
theorem l1k_ignores_types (typeOf ty) (pt : Game → GO → Nat × Int) (g : Game) (x : GO) :
    l1k (lay typeOf ty pt g) (layo typeOf ty pt g x) = l1k g x := l1k_lay typeOf ty pt g x

end CR.CopyCopiable
namespace CR.Tst
open CR CR.Gm
example (g : Game) (a) (t b) : shieldAtt { g with entH := a } t b = shieldAtt g t b := rfl
end CR.Tst
