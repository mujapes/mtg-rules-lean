/-!
# GAP 58 (502.2): day/night check needs "the previous turn's active player" — undefined on turn 1
Engine: turn history is a list; previous = the last COMPLETED turn (extra turns included,
skipped turns never happened). No previous turn -> skip the check.
# GAP 59: land play counted only by 305.2a (one counter + allowances). GAP 60: "generally" ignored.
-/
namespace CR.DayNightPrev

structure Turn where
  active : Nat
  spellsCast : Nat

inductive DN | day | night
  deriving DecidableEq

/-- 502.2: day->night if previous active player cast no spells; night->day if 2+ -/
def check (dn : DN) (history : List Turn) : DN :=
  match history.getLast?, dn with
  | none, d => d
  | some t, .day => if t.spellsCast = 0 then .night else .day
  | some t, .night => if t.spellsCast ≥ 2 then .day else .night

theorem first_turn_skip (d : DN) : check d [] = d := by cases d <;> rfl
theorem quiet_turn_night : check .day [⟨1, 0⟩] = .night := rfl
theorem busy_turn_day : check .night [⟨1, 0⟩, ⟨2, 2⟩] = .day := rfl

end CR.DayNightPrev
