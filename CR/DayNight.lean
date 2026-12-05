/-!
# 732 day and night (with 702.145 daybound/nightbound)
732.2 untap-step check, reading the previous turn's active player's spell count:
* 2a day and 0 spells => night;  2b night and ≥2 spells => day;  2c neither => stays neither
-/
namespace CR.DN

inductive DN where | none | day | night
deriving DecidableEq

def check (s : DN) (spells : Nat) : DN :=
  match s with
  | .none => .none
  | .day => if spells = 0 then .night else .day
  | .night => if 2 ≤ spells then .day else .night

theorem neither_stays (k : Nat) : check .none k = .none := rfl

/-- exactly one spell keeps whatever it is -/
theorem one_spell_keeps (s : DN) : check s 1 = s := by cases s <;> rfl

/-- once day or night, never neither again (732.1: no rule removes both) -/
theorem never_back (s : DN) (k : Nat) (h : s ≠ .none) : check s k ≠ .none := by
  cases s <;> simp [check] at * <;> split <;> simp

theorem to_night_iff (k : Nat) : check .day k = .night ↔ k = 0 := by simp [check]
theorem to_day_iff (k : Nat) : check .night k = .day ↔ 2 ≤ k := by simp [check]
end CR.DN
