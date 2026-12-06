/-!
# GAP 24 (113.10c): "in general the most recent one prevails" is a hedge for 613
General rule: conflicting effects are applied in 613 order (layer, then dependency, then timestamp);
the last one applied wins. "Most recent prevails" is exactly the no-dependency, same-layer case.
Model: effects that SET one value, same layer, no dependency -> fold in timestamp order.
-/
namespace CR.MostRecent

structure Eff where
  ts : Nat
  val : Nat

def applyAll (base : Nat) (es : List Eff) : Nat := es.foldl (fun _ e => e.val) base

/-- with effects in timestamp order, the result is the latest one's value -/
theorem latest_wins (base : Nat) (es : List Eff) (e : Eff) :
    applyAll base (es ++ [e]) = e.val := by
  simp [applyAll, List.foldl_append]

end CR.MostRecent
