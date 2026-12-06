/-!
# GAP 165 (702.37e, 116.2b): turning a face-down permanent up is a special action whose cost is
"the morph cost it would have if it were face up": compute the face-up characteristics with all
continuous effects that would apply (layers), as a PURE view; if that view has no morph ability
(e.g. "loses all abilities" would apply), it can't be turned up by morph. Peeking changes nothing.
-/
namespace CR.MorphFaceUp

structure Ch where
  abilities : List (String × Nat)    -- (keyword, cost)

/-- effects as layer functions applied in order -/
def applyAll (fx : List (Ch → Ch)) (c : Ch) : Ch := fx.foldl (fun a f => f a) c

def morphCost (c : Ch) : Option Nat := (c.abilities.find? (·.1 == "morph")).map (·.2)

def turnUpCost (fx : List (Ch → Ch)) (faceUp : Ch) : Option Nat := morphCost (applyAll fx faceUp)

def loseAll : Ch → Ch := fun _ => ⟨[]⟩

theorem lose_all_blocks (fx : List (Ch → Ch)) (c : Ch) : turnUpCost (fx ++ [loseAll]) c = none := by
  simp [turnUpCost, applyAll, List.foldl_append, loseAll, morphCost]

theorem no_effects_printed (c : Ch) : turnUpCost [] c = morphCost c := rfl

end CR.MorphFaceUp
