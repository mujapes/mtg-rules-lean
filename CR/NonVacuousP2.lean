import CR.NonVacuous
/-!
# R76: a populated witness for the headline theorem
Two seats, each with a 3-card library it owns, 20 life, and card data whose every effect is
real: "player 1 draws a card, then player 0 is dealt 2 damage". RulesOK, RCtxOK and Fresh hold,
so `no_invalid_game_state_ever` speaks about every run from this game (kernel/notes/vacuity-audit.md).
-/
namespace CR.NonVacuousP2
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

def R2 : Rules where
  table := ⟨2, by decide⟩
  abil _ := []
  eff _ := EffI.seq (EffI.draw 1) (EffI.prims 0 [.dmgPl 0 2])
  cost _ := ⟨{}, 0, 0, {}⟩
  sorc _ := false
  ab _ := []
  mab _ := []
  main := true

/-- card k in its owner's library -/
def card (k ow : Nat) : GO :=
  { zone := .library, owner := ow, p := { id := k, ctrl := ow, tough := 1, damage := 0, dt := false, legend := false, name := k } }

def pl0 : CR.SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }

def g2 : Game :=
  { objs := [card 0 0, card 1 0, card 2 0, card 3 1, card 4 1, card 5 1], pls := [pl0, pl0], fresh := 6 }

def s2 : FC := { pos := ⟨1, 0, .untap⟩, cc := { c := { ps := { s := { g := g2 }, active := 0, holder := 0, passes := 0 }, pools := [] } } }

theorem R2_ok : RulesOK R2.table.n R2 := by
  unfold RulesOK; refine ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ e he => by simpa [R2] using he, fun _ _ _ _ => by simp [R2], Nat.le_refl _⟩ <;>
    simp [R2, EffI.seatOK]

theorem X0_ok2 : RCtxOK R2.table.n NonVacuous.X0 := ⟨by intro g ap e h; simp [NonVacuous.X0] at h, by intro g s e h; simp [NonVacuous.X0] at h⟩

theorem s2_fresh : Fresh R2.table.n s2 := by
  constructor <;> simp [s2, g2, card, R2, FCPrio, PrioOK, Seats] <;> decide

/-- concrete corollary: every run (any inputs, any choices) from the populated game is valid -/
theorem populated_never_invalid (ctr cpy dest tgt legal a) (is : List FIn) :
    GameOK R2.table.n (lrun R2 ctr cpy dest tgt legal NonVacuous.X0 a is s2) :=
  no_invalid_game_state_ever R2 R2_ok _ X0_ok2 ctr cpy dest tgt legal a s2 s2_fresh is

end CR.NonVacuousP2
