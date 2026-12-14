import CR.KwEntHook
import CR.TypedGame
/-!
# R75: the headline theorems are not vacuous
`no_invalid_game_state_ever`, `typed_game_ok` and `inst_no_invalid` assume `RulesOK n R`,
`RCtxOK n X` (constraints on card-data FUNCTIONS) and `Fresh n s` (a fact about the initial
state only). Here one concrete rules value, replacement context and initial game satisfy all
three, so each headline theorem has at least one model (kernel/notes/vacuity-audit.md).
-/
namespace CR.NonVacuous
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

/-- one seat, every effect does nothing -/
def R0 : Rules where
  table := ⟨1, Nat.one_pos⟩
  abil _ := []
  eff _ := EffI.prims 0 []
  cost _ := ⟨{}, 0, 0, {}⟩
  sorc _ := false
  ab _ := []
  mab _ := []
  main := true

def X0 : RCtx := {}

/-- the empty initial game -/
def s0 : FC := { pos := ⟨1, 0, .untap⟩, cc := { c := { ps := { s := { g := { objs := [], pls := [] } }, active := 0, holder := 0, passes := 0 }, pools := [] } } }

theorem R0_ok : RulesOK R0.table.n R0 := by
  unfold RulesOK; refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ e he => by simpa [R0] using he, fun _ _ _ _ => by simp [R0], Nat.le_refl _⟩ <;>
    simp [R0, EffI.seatOK]

theorem X0_ok : RCtxOK R0.table.n X0 := ⟨by intro g ap e h; simp [X0] at h, by intro g s e h; simp [X0] at h⟩

theorem s0_fresh : Fresh R0.table.n s0 := by
  constructor <;> simp [s0, R0, FCPrio, PrioOK, Seats] <;> decide

/-- the hypotheses of the headline theorem are jointly satisfiable -/
theorem headline_nonvacuous : ∃ (R : Rules) (X : RCtx) (s : FC),
    RulesOK R.table.n R ∧ RCtxOK R.table.n X ∧ Fresh R.table.n s :=
  ⟨R0, X0, s0, R0_ok, X0_ok, s0_fresh⟩

end CR.NonVacuous
