/-!
# GAP 240 (731.2i vs 712.7/701.27d): transforming a merged permanent
Reading: 731.2i is a specific exception. A merged permanent transforms iff at least one component is
a transformable DFC; then exactly those components flip, the others are untouched. With no such
component, nothing happens (701.27d default).
-/
namespace CR.MergeTr

structure Comp where
  dfc : Bool        -- double-faced and able to transform (712)
  back : Bool       -- back face up?

def transform (cs : List Comp) : List Comp :=
  cs.map (fun c => if c.dfc then { c with back := !c.back } else c)

def canTransform (cs : List Comp) : Bool := cs.any (·.dfc)

theorem none_nothing (cs : List Comp) (h : canTransform cs = false) : transform cs = cs := by
  simp [canTransform] at h
  simp only [transform]
  conv => rhs; rw [← List.map_id cs]
  apply List.map_congr_left; intro c hc; simp [h c hc]

theorem non_dfc_untouched (cs : List Comp) (c : Comp) (hc : c ∈ cs) (h : c.dfc = false) : c ∈ transform cs := by
  simp only [transform, List.mem_map]; exact ⟨c, hc, by simp [h]⟩

theorem twice_back (cs : List Comp) : transform (transform cs) = cs := by
  simp only [transform, List.map_map]
  conv => rhs; rw [← List.map_id cs]
  apply List.map_congr_left; intro c _; obtain ⟨d, b⟩ := c; cases d <;> simp_all
end CR.MergeTr
