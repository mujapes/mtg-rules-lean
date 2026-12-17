import CR.GameValidAllP5
import CR.ActEv
/-!
# 601.2e / 734.1: an illegal cast proposal leaves the game as it was, on the loop's castC (R21)

The loop checks a cast proposal as a whole before anything happens: the object must be castable by
the proposer (hand card of the priority holder or a free-cast permission, findCast), and the
announcement must pass every check (choiceOK: mode/X/targets incl. 305.9, 115.3, 115.5;
costChoiceOK 601.2b; divChoiceOK 601.2d; freeChoiceOK 608.2g; 205.4e since R21). If any part fails
the whole input is a no-op: the loop's state is exactly the state before the proposal (601.2e,
"the game returns to the moment before the casting of that spell was proposed"; 734.1).
-/
namespace CR.IllegalCast
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 601.2e: nothing castable under that index: nothing happens -/
theorem nothing_to_cast (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = none)
    (hg : gyUse R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  have e : gyP R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = s.cc.c.ps.s.g := by
    unfold gyP; rw [if_neg (by simp [hg])]
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, e, hf]

/-- 601.2e/601.6/734.1: a proposal failing any of the announcement checks (including those that make the player no longer allowed to cast it once the proposal is complete, e.g. 205.4e) reverts completely -/
theorem reverts (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : (gyChoiceOK (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name alt && choiceOK (resolutionCastRules (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i o.p.name) s.cc.c.ps.s.g legal o.p.id o.p.name md x tg && costChoiceOK (ckR R o) o.p.name alt adds &&
            divChoiceOK (ckR R o) o.p.name md tg dv &&
            resolutionCastChoiceOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i x alt &&
            !legCastBad s.cc.c (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s := by
  have unchanged : setGame s.cc.c.ps.s.g s.cc.c = s.cc.c := by cases s.cc.c; rfl
  cases ha : auraTargetsOK s.cc.c.ps.s o (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) false tg <;>
    cases he : exileCastQualityOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o <;>
    cases hp : castCostProhibited R s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i <;>
    cases ht : fusedTargetsOK (ckR R o) s.cc.c.ps.s.g o false
      (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) md tg <;>
    simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, chR_up,
      gyP_of_found (ckR R o) _ _ _ o hf, unchanged,
      castCostProhibited_ckR, he, ha, hp, ht, Bool.and_true, Bool.not_false, Bool.not_true, Bool.true_and, hc, Bool.and_false, Bool.false_and]

/-- 601.2e: the division check alone (601.2d) -/
theorem bad_division (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hv : divChoiceOK R o.p.name md tg dv = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s :=
  reverts R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf (by have hv' : divChoiceOK (ckR R o) o.p.name md tg dv = false := hv; simp [hv'])

/-- 601.2e: refuse the X or alternative-cost choice disallowed by the cast permission. -/
theorem bad_free (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hv : resolutionCastChoiceOK s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i x alt = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv) = s :=
  reverts R ctr cpy dest tgt legal X a s i md x tg alt adds dv o hd hf (by simp [hv])

/-- 734.1: moving into a library, moving out of it except to the stack,
shuffling it, and revealing its cards prevent an action from being reversed. -/
def irreversibleLibraryMove (origin destination : Zone) : Bool :=
  destination == .library || (origin == .library && destination != .stack)

def irreversibleLibraryEvent : Event → Bool
  | .zone _ _ origin destination => irreversibleLibraryMove origin destination
  | .ext tag [13, _, _] => tag == ActEv.evTag
  | _ => false

/-- A public reveal from a library is supplied by the procedure performing
it. The zone and shuffle events are available from the game logs. -/
def preservesLibraryAction (before after : Game) (revealedFromLibrary : Bool) : Bool :=
  revealedFromLibrary ||
    (after.evs.drop before.evs.length).any irreversibleLibraryEvent ||
    (after.sevs.drop before.sevs.length).any irreversibleLibraryEvent

inductive RollbackKind where
  | attempt
  | mana (player : Nat)
  | irreversible
  deriving DecidableEq

def classifyRollbackAction (before after : Game) (revealedFromLibrary : Bool)
    (legalManaPlayer : Option Nat) : RollbackKind :=
  if preservesLibraryAction before after revealedFromLibrary then .irreversible
  else (legalManaPlayer.map RollbackKind.mana).getD .attempt

structure RollbackAction (Input : Type) where
  id : Nat
  kind : RollbackKind
  /-- Earlier mana activations whose mana this action spent. -/
  spent : List Nat := []
  input : Input

/-- Determine which actions must be replayed after the illegal action is
discarded. Journal entries are chronological and each spend refers to
an earlier ID. Retaining a mana ability also retains the abilities that
funded it, even when their controllers would have reversed them. -/
def rollbackActions {Input : Type} (reverseMana : Nat → Nat → Bool)
    (journal : List (RollbackAction Input)) : List (RollbackAction Input) :=
  (journal.foldr (fun entry (required, keep) =>
    let retain :=
      match entry.kind with
      | .attempt => false
      | .mana player => required.contains entry.id || !reverseMana player entry.id
      | .irreversible => true
    if retain then (entry.spent ++ required, entry :: keep) else (required, keep))
    (([] : List Nat), [])).2

/-- Replay the retained legal actions using the caller's transition.
The journal is collected before rollback and supplies preserved choices
for the retained actions. -/
def replayRollback {State Input : Type} (step : State → Input → State) (before : State)
    (reverseMana : Nat → Nat → Bool) (journal : List (RollbackAction Input)) : State :=
  (rollbackActions reverseMana journal).foldl (fun state action => step state action.input) before

example : irreversibleLibraryMove .library .stack = false := by decide
example : irreversibleLibraryMove .library .graveyard = true := by decide
example : irreversibleLibraryMove .hand .library = true := by decide

example : irreversibleLibraryEvent (.ext ActEv.evTag [13, 0, 1]) = true := by decide

example :
    (rollbackActions (fun player _ => player == 0)
      ([⟨0, .mana 0, [], 0⟩, ⟨1, .mana 0, [0], 1⟩, ⟨2, .mana 1, [1], 2⟩,
          ⟨3, .mana 0, [], 3⟩, ⟨4, .irreversible, [], 4⟩, ⟨5, .attempt, [3], 5⟩] :
        List (RollbackAction Nat))).map (·.input) = [0, 1, 2, 4] := by decide

end CR.IllegalCast
