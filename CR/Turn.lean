/-!
# CR 500-514 — Turn structure

* 500.1  a turn: beginning phase (untap, upkeep, draw), precombat main, combat
         (beginning of combat, declare attackers, declare blockers, combat damage,
         end of combat), postcombat main, ending phase (end, cleanup)
* 500.2  a step ends when the stack is empty and all players pass (Priority.lean)
* 508.8  if no creatures are declared as attackers, the declare blockers and combat
         damage steps are skipped
* 103.8a in a two-player game the player who plays first skips the draw step of their
         first turn
* 500.3/102.1  turns pass to the next player in turn order
-/

namespace CR

inductive Step where
  | untap | upkeep | draw | main1 | beginCombat | attackers | blockers | damage
  | endCombat | main2 | endStep | cleanup
deriving DecidableEq, Repr

structure TurnPos where
  turn   : Nat      -- turn number, from 1
  active : Nat      -- active player's seat
  step   : Step
deriving DecidableEq, Repr

/-- 500.1 step order inside a turn (`none` after cleanup: the turn is over) -/
def Step.next : Step → Option Step
  | .untap => some .upkeep | .upkeep => some .draw | .draw => some .main1
  | .main1 => some .beginCombat | .beginCombat => some .attackers
  | .attackers => some .blockers | .blockers => some .damage | .damage => some .endCombat
  | .endCombat => some .main2 | .main2 => some .endStep | .endStep => some .cleanup
  | .cleanup => none

/-- advance one step; `attacked` = some creature was declared as an attacker (508.8);
`n` players; 103.8a for the first turn's draw step -/
def advance (n : Nat) (attacked : Bool) (p : TurnPos) : TurnPos :=
  match p.step with
  | .attackers => if attacked then { p with step := .blockers } else { p with step := .endCombat }
  | .upkeep => if p.turn == 1 && n == 2 then { p with step := .main1 } else { p with step := .draw }
  | s => match s.next with
    | some s' => { p with step := s' }
    | none => { turn := p.turn + 1, active := (p.active + 1) % n, step := .untap }

/-! ## Theorems -/

/-- 508.8: no attackers -> blockers and damage steps are skipped -/
theorem no_attack_skips (n : Nat) (p : TurnPos) (h : p.step = .attackers) :
    (advance n false p).step = .endCombat := by
  simp [advance, h]

/-- 103.8a: two players, turn 1: upkeep goes straight to the main phase -/
theorem first_turn_no_draw (p : TurnPos) (h : p.step = .upkeep) (ht : p.turn = 1) :
    (advance 2 true p).step = .main1 := by
  simp [advance, h, ht]

/-- every later turn has a draw step -/
theorem later_turn_draws (n : Nat) (p : TurnPos) (h : p.step = .upkeep) (ht : p.turn ≠ 1) :
    (advance n true p).step = .draw := by
  simp [advance, h, ht]

/-- 500.3/102.1: after cleanup the next player in turn order takes a new turn, starting
with the untap step -/
theorem cleanup_passes_turn (n : Nat) (a : Bool) (p : TurnPos) (h : p.step = .cleanup) :
    advance n a p = { turn := p.turn + 1, active := (p.active + 1) % n, step := .untap } := by
  simp [advance, h, Step.next]

/-- the turn number only changes at cleanup, and then by exactly one -/
theorem turn_monotone (n : Nat) (a : Bool) (p : TurnPos) :
    (advance n a p).turn = p.turn ∨ ((advance n a p).turn = p.turn + 1 ∧ p.step = .cleanup) := by
  unfold advance
  cases hs : p.step <;> simp [Step.next] <;> (try split) <;> simp

def iter {β : Type} (f : β → β) : Nat → β → β
  | 0, x => x
  | k + 1, x => iter f k (f x)

/-- 500.1: from untap, a turn with an attack passes through all twelve steps in order,
and the twelfth advance starts the next player's turn -/
theorem full_turn (n : Nat) (p : TurnPos) (h : p.step = .untap) (ht : p.turn ≠ 1) :
    (iter (advance n true) 12 p) = { turn := p.turn + 1, active := (p.active + 1) % n, step := .untap } := by
  obtain ⟨t, a, s⟩ := p
  simp only at h ht; subst h
  simp [iter, advance, Step.next, ht]

end CR
