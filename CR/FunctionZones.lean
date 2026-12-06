/-!
# GAP 26 (113.6a-p): where an ability functions — one general rule for 13 overlapping clauses
Engine decision: an ability carries a zone mask, computed at load:
  1. explicit text (113.6b "functions from X", 113.6c "everywhere except X") decides alone;
  2. otherwise the UNION of masks from every applicable clause (a, d-p) — overlaps only widen
     ("functions in X" in each clause never says "only", except b and m);
  3. 113.6m ("moves it out of zone Z") is an explicit "only" and acts like (1);
  4. none applicable -> 113.6 default (stack for instant/sorcery, battlefield otherwise).
-/
namespace CR.FunctionZones

abbrev Mask := List Nat   -- zone ids

inductive Src
  | explicit (m : Mask)     -- 113.6b/c/m
  | clause (m : Mask)       -- 113.6a, d-l, n, p

def mask (dflt : Mask) (srcs : List Src) : Mask :=
  match srcs.findSome? (fun | .explicit m => some m | _ => none) with
  | some m => m
  | none =>
    let u := srcs.flatMap (fun | .clause m => m | _ => [])
    if u.isEmpty then dflt else u

theorem default_when_none (d : Mask) : mask d [] = d := rfl

theorem explicit_wins (d m : Mask) (rest : List Src) : mask d (.explicit m :: rest) = m := rfl

/-- 113.6e + 113.6f overlap (cast-from-zone restriction): union = everywhere either says -/
theorem overlap_union (d a b : Mask) (h : a ++ b ≠ []) :
    mask d [.clause a, .clause b] = a ++ b := by
  simp [mask, List.isEmpty_iff, h]

end CR.FunctionZones
