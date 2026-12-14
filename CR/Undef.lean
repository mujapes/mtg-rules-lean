import CR.GameValidP3
import CR.CostActs

/-!
# GAP 11: five meanings of "undefined", one rule
107.2 number -> 0; 106.5 undefined mana type -> no mana; 701.23c undefined search quality -> finds
nothing; 903.4f undefined color identity part -> does nothing. Common rule: an undefined value is the
NEUTRAL element of the operation that consumes it (0 for +, [] for ++ / union), so it adds nothing.
-/
namespace CR.Undef
open CR.Gm

class Neutral (α : Type) where
  op : α → α → α
  e : α
  left : ∀ a, op e a = a
  right : ∀ a, op a e = a

def resolve {α} [Neutral α] : Option α → α
  | some a => a
  | none => Neutral.e

instance : Neutral Nat := ⟨(· + ·), 0, Nat.zero_add, Nat.add_zero⟩
instance {β} : Neutral (List β) := ⟨(· ++ ·), [], List.nil_append, List.append_nil⟩

/-- the one theorem: combining with an undefined value changes nothing -/
theorem undef_inert {α} [Neutral α] (a : α) : Neutral.op a (resolve (none : Option α)) = a := Neutral.right a

/-- 107.2: undefined number counts as 0 -/
example : resolve (none : Option Nat) = 0 := rfl
/-- 106.5 / 701.23c / 903.4f: undefined mana / search / identity part contributes nothing -/
example (l : List Nat) : l ++ resolve (none : Option (List Nat)) = l := undef_inert l
/-- 903.4f / 702.124c: read printed color identity by stable commander key.
None represents a missing commander. A colorless commander has identity zero. -/
def commanderColorIdentity (printedIdentity : Nat → Nat) (g : Game) (player : Nat) : Option Nat :=
  let keys := g.objs.filterMap fun o =>
    if o.owner == player && !o.token && !o.copy then o.cmdr else none
  match keys with
  | [] => none
  | key :: rest => some (rest.foldl (fun colors k => colors ||| printedIdentity k) (printedIdentity key))

/-- An undefined color identity skips just this part of an ability. -/
def colorIdentityEffect (printedIdentity : Nat → Nat) (player : Nat) (effect : Nat → GameValid.EffI) :
    GameValid.EffI :=
  .look (fun g => ((commanderColorIdentity printedIdentity g player).map Nat.succ).getD 0) fun
    | 0 => .prims 0 []
    | colors + 1 => effect colors

theorem colorIdentityEffect_undefined (printedIdentity : Nat → Nat) (player : Nat)
    (effect : Nat → GameValid.EffI) (g : Game)
    (undef : commanderColorIdentity printedIdentity g player = none) :
    (colorIdentityEffect printedIdentity player effect).run g = g := by
  simp [colorIdentityEffect, GameValid.EffI.run, runPrims, undef]

/-- An undefined color identity makes a cost that refers to it unpayable. -/
def colorIdentityCost (printedIdentity : Nat → Nat) (player : Nat) (late : Bool)
    (pay : Nat → Game → Option Game) : CostActs.Act Game where
  pay g := (commanderColorIdentity printedIdentity g player).bind (fun colors => pay colors g)
  late := late

theorem colorIdentityCost_undefined (printedIdentity : Nat → Nat) (player : Nat) (late : Bool)
    (pay : Nat → Game → Option Game) (g : Game)
    (undef : commanderColorIdentity printedIdentity g player = none) :
    (colorIdentityCost printedIdentity player late pay).pay g = none := by
  simp [colorIdentityCost, undef]

end CR.Undef
