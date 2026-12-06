/-!
# GAP 94 (701.7b): token replacements: on CREATE see printed token values (before continuous
effects); on ENTER see values with continuous effects. Two hooks, two snapshots.
# GAP 95 (701.9c): a cost needing a characteristic of a card discarded face-hidden is unpayable
-> rewind (734). Engine: discarded cards carry `revealed`; cost check requires it.
# GAP 96 (701.10b/11b): "double power" = gain +X/+0 where X = power at resolution, frozen.
Later pumps aren't doubled; negative power doubles to more negative (X < 0).
-/
namespace CR.TokenDoubleDiscard

/-- double: freeze X at resolution, add it as a modifier -/
def doubleNow (p : Int) : Int := p   -- the frozen +X
def finalPower (base : Int) (frozenX : Int) (laterPump : Int) : Int := base + frozenX + laterPump

theorem later_not_doubled : finalPower 2 (doubleNow 2) 3 = 7 := rfl
theorem negative_doubles : finalPower (-1) (doubleNow (-1)) 0 = -2 := rfl

structure Discarded where
  revealed : Bool
  isCreature : Bool

def costOK (d : Discarded) : Bool := d.revealed && d.isCreature

theorem hidden_fails (c : Bool) : costOK ⟨false, c⟩ = false := rfl

inductive Hook | onCreate | onEnter

def sees (h : Hook) (printed withEffects : Nat) : Nat :=
  match h with
  | .onCreate => printed
  | .onEnter => withEffects

theorem create_printed : sees .onCreate 1 3 = 1 := rfl
theorem enter_effects : sees .onEnter 1 3 = 3 := rfl

end CR.TokenDoubleDiscard
