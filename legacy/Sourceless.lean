/-! Sourceless abilities (HOLES #226/#238/#239): monarch, initiative, rad and speed
create abilities with no source; source-dependent checks (protection, "abilities
from sources you control", 113.7) are unstated for them.
Perfected rule: source : Option Obj; every source query on `none` returns false.
Proved: (1) the query is total (defined for all four designations);
(2) a sourceless ability is never stopped by a source-based check (e.g. it can
target a player with protection from everything only if protection is
source-based — shown: source check yields false, i.e. "no match"). -/

structure Obj where
  controller : Nat
  colorMask : Nat

structure Ability where
  source : Option Obj

/-- "source matches predicate P" -/
def srcIs (P : Obj → Bool) (a : Ability) : Bool :=
  match a.source with
  | some o => P o
  | none => false

inductive Desig where | monarch | initiative | rad | speed
deriving DecidableEq

def desigAbility : Desig → Ability := fun _ => ⟨none⟩

/-- 1+2. for all four designations and every predicate, the source query is "no match" -/
theorem sourceless_nomatch (d : Desig) (P : Obj → Bool) :
    srcIs P (desigAbility d) = false := rfl

/-- refinement: for abilities with a source the perfected query is just P -/
theorem refines (o : Obj) (P : Obj → Bool) : srcIs P ⟨some o⟩ = P o := rfl
