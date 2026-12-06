/-!
# GAP 51 (400.6): contradictory effects on a moving object — controller picks ONE effect
"What that effect does" is read narrowly: the chosen effect is applied as written (its own
options), not free invention. Engine: choice ∈ effects; outcome = that effect's destination.
# GAP 53 (405.4 vs 112.2/707.10): controller of a spell/copy = player who put it on the stack
(112.2), which equals the caster for cast spells; copies (not cast) still get a controller.
# GAP 52: duplicated paragraphs, n/a.
-/
namespace CR.MoveConflict

abbrev Dest := Nat

def resolveMove (effects : List Dest) (choice : Fin effects.length) : Dest := effects.get choice

theorem chosen_is_one_of (es : List Dest) (c : Fin es.length) : resolveMove es c ∈ es :=
  List.get_mem es c

structure StackObj where
  putBy : Nat
  castBy : Option Nat   -- none for copies (707.10)

def controller (o : StackObj) : Nat := o.putBy

theorem cast_agrees (p : Nat) : controller ⟨p, some p⟩ = p := rfl
theorem copy_has_controller (p : Nat) : controller ⟨p, none⟩ = p := rfl

end CR.MoveConflict
