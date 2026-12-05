/-!
# 702.146 disturb: cast this double-faced card TRANSFORMED from your graveyard for the disturb cost;
it resolves and enters back face up (146b, 712.8c). The "if it would be put into a graveyard,
exile it instead" text is printed on the back faces (card data, not this rule).
-/
namespace CR.Dist

inductive Face where | front | back
deriving DecidableEq

def entersFace (castWithDisturb : Bool) : Face := if castWithDisturb then .back else .front
def castOK (fromGy : Bool) (withDisturb : Bool) : Bool := !withDisturb || fromGy

theorem disturb_back : entersFace true = .back := rfl
theorem normal_front : entersFace false = .front := rfl
theorem disturb_only_gy : castOK false true = false := rfl
end CR.Dist
