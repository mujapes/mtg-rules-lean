/-!
# GAP 4: exactly when mana abilities may be activated (117.1d / 605.3a, MTR 4.2)
Our rule (narrow, literal): only at (a) priority, (b) a mana payment inside casting/activating,
(c) an explicit "pay {..}" asked by a rule or effect. Mid-resolution with no payment asked = NO.
605.3b: activating one never touches the stack.
-/
namespace CR.ManaWin

inductive Ctx where
  | priority
  | castPay          -- 601.2g/h payment step of casting/activating
  | effectPay        -- a resolving effect/rule asks for a mana payment
  | resolving        -- resolving, no payment asked
  | other            -- e.g. turn-based actions, SBA check, declaring attackers
deriving DecidableEq

def may : Ctx → Bool
  | .priority | .castPay | .effectPay => true
  | _ => false

theorem not_mid_resolution : may .resolving = false := rfl
theorem not_during_sba : may .other = false := rfl
theorem when_asked : may .effectPay = true := rfl

/-- 605.3b: mana abilities resolve immediately; the stack is the same object before and after -/
def activate {St Pool} (stack : List St) (pool : Pool) (add : Pool → Pool) : List St × Pool := (stack, add pool)
theorem stack_untouched {St Pool} (s : List St) (p : Pool) (f : Pool → Pool) : (activate s p f).1 = s := rfl
end CR.ManaWin
