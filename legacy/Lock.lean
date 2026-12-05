/-! Locked affected set vs dependency (HOLES #2). 613.6: an effect that started applying
in an earlier layer keeps the same set of objects in later layers. 613.8a(b): E depends
on F if applying F would change "what E applies to".
Model: E's affected set in a later layer is either locked (from its first layer) or
computed from the current state. Proved: (1) when E is locked, no F changes what
E applies to, so 613.8a(b)'s "applies to" clause never makes E dependent in that layer
— the two rules are consistent if dependency is judged on the locked set;
(2) when unlocked, F can create a dependency. Perfected: 613.8a reads "what it applies
to, as fixed by 613.6 where that rule applies". -/

abbrev State := Nat
abbrev Set' := Nat   -- abstract set id

structure EffE where
  locked : Option Set'          -- some s = 613.6 lock
  compute : State → Set'

def appliesTo (e : EffE) (st : State) : Set' := e.locked.getD (e.compute st)

/-- E depends on F (applies-to clause): applying F (state change) changes E's set -/
def dependsAT (e : EffE) (f : State → State) (st : State) : Bool :=
  appliesTo e (f st) != appliesTo e st

theorem locked_never_depends (e : EffE) (s : Set') (h : e.locked = some s)
    (f : State → State) (st : State) : dependsAT e f st = false := by
  simp [dependsAT, appliesTo, h]

theorem unlocked_can_depend :
    dependsAT ⟨none, id⟩ (· + 1) 0 = true := by decide
