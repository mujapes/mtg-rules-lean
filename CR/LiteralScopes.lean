/-!
# GAPS 34 + 35: two literal asymmetries, encoded so the engine cannot drift
34 (123.8 vs 122.1a): P/T STICKERS apply to a creature OR Vehicle card outside the battlefield;
   +X/+Y COUNTERS only to a creature card. A Vehicle card gets sticker P/T, not counter P/T.
35 (201.2c): "different name" — an object with no name is never different from anything,
   but a named object IS different from a nameless one (asymmetric relation).
-/
namespace CR.LiteralScopes

structure Card where
  creature : Bool
  vehicle  : Bool

def stickerPT (c : Card) : Bool := c.creature || c.vehicle   -- 123.8
def counterPT (c : Card) : Bool := c.creature                -- 122.1a

theorem vehicle_split : stickerPT ⟨false, true⟩ = true ∧ counterPT ⟨false, true⟩ = false := ⟨rfl, rfl⟩

/-- 201.2c: a "is different from" b -/
def differentName (a b : Option String) : Bool :=
  match a, b with
  | none, _ => false
  | some _, none => true
  | some x, some y => x != y

theorem nameless_never_different (b : Option String) : differentName none b = false := rfl
theorem asymmetric : differentName (some "A") none = true ∧ differentName none (some "A") = false :=
  ⟨rfl, rfl⟩

end CR.LiteralScopes
