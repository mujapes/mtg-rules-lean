import CR.Turn
/-!
# 505.1-505.5, 507.1-2, 511.1-3, 512.1, 513.2 — turn-based actions at step starts
* 505.1 two main phases, separated by combat; 505.2 a main phase has no steps
* 505.3-5 precombat main ONLY, in order: archenemy scheme, Saga lore counters, Attractions
* 507.1-2 beginning of combat: choose defending player (some multiplayer), then priority
* 511.1-3 end of combat: no TBAs; "at end of combat" triggers as it begins; when it ends,
  everything is removed from combat
* 512.1 ending phase = end + cleanup
* 513.2 "at the beginning of the end step" only triggers AT the start: a permanent entering
  during the step waits for the next turn's end step
-/
namespace CR.TurnTBA
open CR

inductive TBA | scheme | sagaLore | attractions | chooseDefender | removeFromCombat
  deriving DecidableEq

/-- TBAs performed as the step begins (505.3-5 / 507.1), and as it ends (511.3) -/
def atStart (archenemy multiChoose : Bool) : Step → List TBA
  | .main1 => (if archenemy then [.scheme] else []) ++ [.sagaLore, .attractions]
  | .beginCombat => if multiChoose then [.chooseDefender] else []
  | _ => []

def atEnd : Step → List TBA
  | .endCombat => [.removeFromCombat]
  | _ => []

theorem lore_only_precombat (a m : Bool) (s : Step) (h : TBA.sagaLore ∈ atStart a m s) : s = .main1 := by
  cases s <;> simp_all [atStart] <;> split at h <;> simp_all

theorem postcombat_main_quiet (a m : Bool) : atStart a m .main2 = [] := rfl

theorem scheme_before_lore (m : Bool) : atStart true m .main1 = [.scheme, .sagaLore, .attractions] := rfl

theorem end_combat_no_start_tba (a m : Bool) : atStart a m .endCombat = [] := rfl

theorem removed_at_end_of_combat : atEnd .endCombat = [.removeFromCombat] := rfl

/-- 505.1 the two main phases are separated by combat in Step.next order -/
theorem mains_separated : Step.next .main1 = some .beginCombat ∧ Step.next .endCombat = some .main2 := ⟨rfl, rfl⟩

/-- 512.1 ending phase = end then cleanup, then the turn is over -/
theorem ending_two_steps : Step.next .endStep = some .cleanup ∧ Step.next .cleanup = none := ⟨rfl, rfl⟩

/-- 513.2: a "beginning of step" trigger fires only on the transition INTO the step -/
def beginTrig (target : Step) (before after : Step) : Bool := before != target && after == target
theorem no_mid_step_trigger (s : Step) : beginTrig s s s = false := by simp [beginTrig]

end CR.TurnTBA
