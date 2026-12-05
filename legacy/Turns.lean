/-! Turn order with skipped and extra turns (500.7, 500.11, 614.10). XMage turnmod/SkipTurnTest
(Eater of Days: "you skip your next two turns"). A skipped turn doesn't happen at all, so it
gets no turn number (614.10a). Extra turns: the most recently created is taken first (500.7). -/
structure TS where
  active : Nat          -- player who took the last turn (1 or 2)
  skip1 : Nat           -- turns player 1 still skips
  skip2 : Nat
  extra : List Nat      -- pending extra turns, most recent first
deriving DecidableEq, Repr

def other (p : Nat) : Nat := if p == 1 then 2 else 1

-- who takes the next turn, and the updated state (fuel bounds the skipping)
def nextTurn : Nat → TS → Nat × TS
  | 0, s => (other s.active, s)
  | n+1, s =>
    match s.extra with
    | p :: rest => (p, { s with active := p, extra := rest })
    | [] =>
      let p := other s.active
      if p == 1 && s.skip1 > 0 then nextTurn n { s with active := p, skip1 := s.skip1 - 1 }
      else if p == 2 && s.skip2 > 0 then nextTurn n { s with active := p, skip2 := s.skip2 - 1 }
      else (p, { s with active := p })

-- the players of the next k numbered turns
def turnsFrom : Nat → TS → List Nat
  | 0, _ => []
  | k+1, s => let (p, s') := nextTurn 8 s; p :: turnsFrom k s'

-- Eater of Days cast on turn 1 (A = 1): turns 2..5 are B, B, B, A; A's first upkeep after is turn 5
theorem eater_of_days :
    turnsFrom 4 { active := 1, skip1 := 2, skip2 := 0, extra := [] } = [2, 2, 2, 1] := by decide

-- extra turns: two created in order (A then B) -> B's (most recent) first
theorem extra_turn_order :
    turnsFrom 3 { active := 1, skip1 := 0, skip2 := 0, extra := [2, 1] } = [2, 1, 2] := by decide

-- XMage ExtraTurnsTest.test_EmrakulMustGiveExtraTurn: B's turn 4 (controlled by A; turn
-- control not modelled) ends with B owed an extra turn: 5 = B (extra), 6 = A, 7 = B.
theorem emrakul_extra_turn :
    turnsFrom 3 { active := 2, skip1 := 0, skip2 := 0, extra := [2] } = [2, 1, 2] := by decide
