/-!
# GAP 112 (701.27j vs 712.10): entering transformed with an instant/sorcery back face -> stays
in its previous zone or goes to graveyard instead (literal exception).
# GAP 113 (701.30d): clash: a player wins iff their revealed MV is STRICTLY higher than every
other player's; ties -> nobody wins.
# GAP 114 (701.32b): "set a scheme in motion" is an event even if nothing physically moved.
-/
namespace CR.ClashScheme

def wins (mine : Nat) (others : List Nat) : Bool := others.all (· < mine)

theorem tie_no_win : wins 3 [3] = false := rfl
theorem strict_win : wins 4 [3, 2] = true := rfl

inductive Back | permanent | instantOrSorcery

def enterTransformed : Back → Bool    -- true = enters the battlefield
  | .permanent => true
  | .instantOrSorcery => false

theorem sorcery_back_no_enter : enterTransformed .instantOrSorcery = false := rfl

def schemeEvents (setInMotion : Bool) (_moved : Bool) : Nat := if setInMotion then 1 else 0

theorem event_without_move : schemeEvents true false = 1 := rfl

end CR.ClashScheme
