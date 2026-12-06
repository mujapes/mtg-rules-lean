/-!
# GAP 45 (301.5e vs 303.4i): entering "attached to" something it can't be attached to (literal)
Equipment/Fortification: enters UNATTACHED. Aura: doesn't enter; stays in its zone
(graveyard if it was a resolving spell). Different kinds, different outcomes, by design:
an Aura is meaningless unattached, Equipment isn't.
# GAP 47 (306.5 vs 310.4): loyalty "only planeswalkers", defense "battles" — treat both exclusive.
-/
namespace CR.AttachFailExclusive

inductive Kind | equipment | aura
inductive Where | battlefieldUnattached | staysInZone | graveyard

def onIllegalAttach (k : Kind) (fromStack : Bool) : Where :=
  match k with
  | .equipment => .battlefieldUnattached
  | .aura => if fromStack then .graveyard else .staysInZone

theorem equip_unattached (s : Bool) : onIllegalAttach .equipment s = .battlefieldUnattached := rfl
theorem aura_from_stack : onIllegalAttach .aura true = .graveyard := rfl

inductive T | planeswalker | battle | other
  deriving DecidableEq

def hasLoyalty (t : T) : Bool := t == .planeswalker
def hasDefense (t : T) : Bool := t == .battle

theorem exclusive : hasLoyalty .other = false ∧ hasDefense .other = false := ⟨rfl, rfl⟩

end CR.AttachFailExclusive
