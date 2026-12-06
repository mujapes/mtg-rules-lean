/-!
# GAP 121 (701.42c): a failed meld leaves a token in exile; it ceases to exist only via the
SBA 704.5d (token in a non-battlefield zone) — the failure path is SBA-driven (literal).
# GAP 122 (701.43b): exert is one bit "doesn't untap during your next untap step"; exerting again
before that step doesn't stack.
# GAP 123 (701.44d): several permanents exploring at once explore one at a time; order chosen.
-/
namespace CR.ExertExplore

structure P where
  exerted : Bool

def exert (_p : P) : P := ⟨true⟩
def untapStep (p : P) : P × Bool := (⟨false⟩, !p.exerted)   -- (new state, untaps?)

theorem twice_once : untapStep (exert (exert ⟨false⟩)) = (⟨false⟩, false) := rfl
theorem next_step_untaps : (untapStep (untapStep (exert ⟨false⟩)).1).2 = true := rfl

def tokenSurvivesSBA (inBattlefield : Bool) : Bool := inBattlefield

theorem exiled_token_gone : tokenSurvivesSBA false = false := rfl

end CR.ExertExplore
