import CR.GameValidAllP4
/-!
# W3 warm-up: cost changes do not reach what is already on the stack (602.4)

On the loop the costs of a spell or ability are paid when the cast/activation input goes through
(castC, activate); the resolution of a stack entry reads only the effect table of the loop (effLoop:
the card's effect with the chosen mode/X/kicker, the cascade engine, the loop context). So any
change of the cost data — an ability that alters costs — leaves every entry already on the stack
resolving exactly as before.
-/
namespace CR.CovW3_W2a
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (602.4, 601.2f-h): the effect any stack entry resolves with is independent of the cost
data (mana costs, reductions, alternative and additional costs offered): changing them after the
entry was put on the stack changes nothing about its resolution -/
theorem resolve_ignores_costs (s : FC) (R : Rules) (k : Nat × Nat) (cost : Nat → Cost) (cred : Game → Nat → Nat → Nat)
    (credC : Game → Nat → Nat → Cost) (credA : Game → Nat → Nat → Option Nat → Nat) (alts adds : Nat → List Cost) :
    effLoop s { R with cost := cost, cred := cred, credC := credC, credA := credA, alts := alts, adds := adds } k = effLoop s R k := rfl

/-- the loop's resolution table (rulesC) likewise -/
theorem rulesC_ignores_costs (s : FC) (R : Rules) (cost : Nat → Cost) (k : Nat × Nat) :
    (rulesC s { R with cost := cost }).eff k = (rulesC s R).eff k := rfl

end CR.CovW3_W2a
