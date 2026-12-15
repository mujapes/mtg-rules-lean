/-!
# GAP 42 (202.3f vs 202.3g): mana value of hybrid / Phyrexian symbols (literal)
Hybrid {2/B} counts its LARGEST mana component (2). Phyrexian {B/P} counts 1: the life
alternative is not mana, so "largest MANA component" covers both. One rule: MV of a symbol =
max over its mana options; non-mana options (life) never count.
# GAP 43 (302.4 vs 208.3): P/T outside the battlefield — follow 208.3 (more specific): a card
with printed P/T has it in any zone, creature or not (Vehicle card in graveyard).
-/
namespace CR.MVSymbols

inductive Opt
  | mana (n : Nat)
  | colored (color : Fin 5)
  | life (n : Nat)

def colorOf : Opt → Nat
  | .colored color => 2 ^ color.val
  | _ => 0

def manaOf : Opt → Nat
  | .mana n => n
  | .colored _ => 1
  | .life _ => 0

def symMV (opts : List Opt) : Nat := (opts.map manaOf).foldl max 0

theorem hybrid_2B : symMV [.mana 2, .mana 1] = 2 := rfl
theorem phyrexian_B : symMV [.mana 1, .life 2] = 1 := rfl

structure Card where
  printedPT : Option (Nat × Nat)
  creature  : Bool

/-- 208.3: printed P/T exists off-battlefield regardless of creature type -/
def ptOff (c : Card) : Option (Nat × Nat) := c.printedPT

theorem vehicle_has_pt : ptOff ⟨some (3, 3), false⟩ = some (3, 3) := rfl

end CR.MVSymbols
