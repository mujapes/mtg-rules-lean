import CR.Turn
/-!
# 500.1 / 505.1a / 511.2: the order of steps inside a turn (R21)

On the base turn advance (Turn.advance, also what the loop's advanceG follows when no effect adds
or skips a step): every advance that does not end the turn moves strictly forward in the 500.1
order (idx_lt), so a step never comes back within a turn. Hence the first main phase (main1) is the
precombat one and comes before every combat step, and main2 after all of them (505.1a); the end of
combat step is the last step of the combat phase, so "until end of combat" ends with it (511.2).
Extra steps from effects (Rules.extra, 500.8-500.10) are positions chosen by card data and are not
covered here (GAPS 316).
-/
namespace CR.PhaseOrder
open CR

/-- position of a step in 500.1 order -/
def idx : Step → Nat
  | .untap => 0 | .upkeep => 1 | .draw => 2 | .main1 => 3 | .beginCombat => 4 | .attackers => 5
  | .blockers => 6 | .damage => 7 | .endCombat => 8 | .main2 => 9 | .endStep => 10 | .cleanup => 11

/-- the combat phase's steps (506.1) -/
def isCombat : Step → Bool
  | .beginCombat | .attackers | .blockers | .damage | .endCombat => true
  | _ => false

/-- 500.1: inside a turn the advance only moves forward -/
theorem idx_lt (n : Nat) (a : Bool) (p : TurnPos) (h : p.step ≠ .cleanup) :
    idx p.step < idx (advance n a p).step ∧ (advance n a p).turn = p.turn := by
  cases hs : p.step <;> simp only [advance, hs, Step.next] <;> (try split) <;> simp_all [idx]

/-- 505.1a: the precombat main phase comes before every combat step -/
theorem main1_before_combat (s : Step) (h : isCombat s = true) : idx .main1 < idx s := by
  cases s <;> simp_all [isCombat, idx]

/-- 505.1a: the postcombat main phase comes after every combat step -/
theorem main2_after_combat (s : Step) (h : isCombat s = true) : idx s < idx .main2 := by
  cases s <;> simp_all [isCombat, idx]

/-- 511.2: end of combat is the last step of the combat phase: the next step is not a combat step -/
theorem endCombat_last (n : Nat) (a : Bool) (p : TurnPos) (h : p.step = .endCombat) :
    isCombat (advance n a p).step = false := by
  simp [advance, h, Step.next, isCombat]

/-- 506.1: from beginning of combat until end of combat every advance stays in the combat phase -/
theorem combat_stays (n : Nat) (a : Bool) (p : TurnPos) (h : isCombat p.step = true) (he : p.step ≠ .endCombat) :
    isCombat (advance n a p).step = true := by
  cases hs : p.step <;> simp only [advance, hs, Step.next] <;> (try split) <;> simp_all [isCombat]

end CR.PhaseOrder
