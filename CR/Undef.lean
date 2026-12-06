/-!
# GAP 11: five meanings of "undefined", one rule
107.2 number -> 0; 106.5 undefined mana type -> no mana; 701.23c undefined search quality -> finds
nothing; 903.4f undefined color identity part -> does nothing. Common rule: an undefined value is the
NEUTRAL element of the operation that consumes it (0 for +, [] for ++ / union), so it adds nothing.
-/
namespace CR.Undef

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
end CR.Undef
