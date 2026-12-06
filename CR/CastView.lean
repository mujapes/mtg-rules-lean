/-!
# GAPS 164, 211 (+165) one general rule (601.3e): whether a card may be cast, and every
cost/permission/prohibition effect applied while casting, read the characteristics the spell
WILL HAVE on the stack: printed characteristics transformed by the chosen casting mode
(face down 702.37c, bestow 702.103d, prototype, adventure, split half). 165: turning face up
reads a hypothetical face-up view; computing a view never changes the game.
-/
namespace CR.CastView

structure Ch where
  name : String
  types : List String
  colors : List String
  mv : Nat

inductive Mode | normal | faceDown | bestow | alt (f : Ch → Ch)

def view (m : Mode) (c : Ch) : Ch :=
  match m with
  | .normal => c
  | .faceDown => ⟨"", ["Creature"], [], 0⟩
  | .bestow => { c with types := (c.types.filter (· != "Creature")) ++ ["Enchantment", "Aura"] }
  | .alt f => f c

/-- every casting check is some predicate on characteristics -/
def mayCast (rules : List (Ch → Bool)) (m : Mode) (c : Ch) : Bool := rules.all (· (view m c))

/-- general: the outcome depends on the card ONLY through its view -/
theorem only_view (rules) (m m' : Mode) (c c' : Ch) (h : view m c = view m' c') :
    mayCast rules m c = mayCast rules m' c' := by simp [mayCast, h]

/-- face down: all face-down casts look identical, whatever the real card -/
theorem facedown_uniform (rules) (c c' : Ch) : mayCast rules .faceDown c = mayCast rules .faceDown c' := rfl

/-- bestow: a "creature spells only" permission never admits a bestowed cast -/
def creatureOnly : Ch → Bool := fun c => c.types.contains "Creature"
theorem bestow_not_creature (c : Ch) : creatureOnly (view .bestow c) = false := by
  simp [creatureOnly, view]

end CR.CastView
