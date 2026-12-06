import CR.PTLayered
/-!
# GAPS 249 witness: a P/T-reading static ability, old rule vs staged rule

A 2/2 (card name 7) with "this gets +1/+0 as long as its power is 2 or less".
* old rule `ptS` (reads stored P/T): recomputing flips 2 -> 3 -> 2, so `ptS` is NOT idempotent
  for this card (`PTBlind` really was needed there).
* staged rule `ptL` (613.4: 7c sees the 7b result = printed 2): power 3, stable.
-/
namespace CR.PTLayeredEx
open CR CR.Gm CR.PTStatic CR.PTLayered

/-- "+1/+0 while power ≤ 2", reading the power the view shows -/
def smallBoost : Sab := fun _ src =>
  if src.p.power ≤ 2 then [(src.p.id, .ptMod, fun pt => (pt.1 + 1, pt.2))] else []

def sab : Nat → List Sab := fun n => if n == 7 then [smallBoost] else []
def base : Nat → Int × Int := fun _ => (2, 2)

def bear : GO :=
  { zone := .battlefield, p := { id := 0, ctrl := 0, tough := 2, damage := 0, dt := false,
                                  legend := false, name := 7, power := 2 } }
def g0 : Game := { objs := [bear], pls := [] }

def powers (g : Game) : List Nat := g.objs.map (·.p.power)

/-- old rule oscillates: 2 -> 3 -> 2 -/
theorem old_flips :
    powers (Gm.setPT (ptS base sab []) g0) = [3] ∧
    powers (Gm.setPT (ptS base sab []) (Gm.setPT (ptS base sab []) g0)) = [2] := by
  native_decide

/-- staged rule: 3, and it stays 3 -/
theorem staged_stable :
    powers (Gm.setPT (ptL base sab []) g0) = [3] ∧
    powers (Gm.setPT (ptL base sab []) (Gm.setPT (ptL base sab []) g0)) = [3] := by
  native_decide

end CR.PTLayeredEx
