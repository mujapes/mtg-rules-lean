import CR.GameLeaveAll
import CR.PlayerControl
import CR.Visibility

/-! # 724: player control at the input and visibility boundaries -/

namespace CR.PlayerControlLoop
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.PlayerControl

/-- The rules assign a seat to each single-player decision. A combined
combat-damage declaration requires decisions from multiple seats. -/
def decidingSeat (R : Rules) (s : FC) : FIn → Option Nat
  | .m (.cast player _) _ | .m (.act player _ _ _) _ | .m (.mana player _ _ _) _ => some player
  | .m .pass _ => some s.cc.c.ps.holder
  | .castC card _ _ _ _ _ _ _ => some (castPl s.cc.c.ps.s.g s.cc.c.ps.holder card)
  | .land card => some (landActor R s card)
  | .order player _ _ _ | .protect player _ _ | .up player _ | .exileSA player _ _
  | .sa player _ | .concede player => some player
  | .attack _ | .band _ | .discard _ => some s.pos.active
  | .block _ => some ((s.pos.active + 1) % R.table.n)
  | .fight _ => none

def maySubmit (R : Rules) (s : FC) (speaker : Nat) : FIn → Bool
  | .concede player => speaker == player
  | input => (decidingSeat R s input).any fun player =>
    speaker == choiceController s.cc.c.ps.s.g player

/-- 724.7: a control effect can narrow the rule inputs submitted
for the controlled seat. Concession remains the player's own decision. -/
def controlInputAllowed (policyAllows : Nat → Game → Nat → FIn → Bool)
    (R : Rules) (s : FC) (input : FIn) : Bool :=
  match input with
  | .concede _ => true
  | _ => (decidingSeat R s input).all fun seat =>
    let game := s.cc.c.ps.s.g
    (choicePolicy game seat).all fun policy => policyAllows policy game seat input

@[simp] theorem controlInputAllowed_unrestricted (R : Rules) (s : FC) (input : FIn) :
    controlInputAllowed (fun _ _ _ _ => true) R s input = true := by
  have allTrue {α : Type} (value : Option α) : value.all (fun _ => true) = true := by
    cases value <;> rfl
  unfold controlInputAllowed
  split <;> simp only [allTrue]

/-- Authenticate the decision maker and then submit the ordinary input
with the same acting seat, cards, and payment information. -/
def controlledStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (attacked : Bool)
    (s : FC) (speaker : Nat) (input : FIn)
    (policyAllows : Nat → Game → Nat → FIn → Bool := fun _ _ _ _ => true) : FC :=
  if maySubmit R s speaker input && controlInputAllowed policyAllows R s input then lstep R ctr cpy dest tgt legal X attacked s input else s

/-- Share only the looked-at faces of a controlled player's in-game cards.
The ordinary viewer still sees every face they can inspect in their own right. -/
def controlledFaceVisible (g : Game) (viewer : Nat) (o : GO) : Bool :=
  Visibility.faceVisible g viewer o ||
    (o.zone != .outside && !(g.outside.any (·.p.id == o.p.id)) &&
      ((List.range g.pls.length).any fun player =>
        player != viewer && choiceController g player == viewer && Visibility.faceVisible g player o))

theorem outside_uses_own_visibility (g : Game) (viewer : Nat) (o : GO)
    (outside : o.zone = .outside) :
    controlledFaceVisible g viewer o = Visibility.faceVisible g viewer o := by
  simp [controlledFaceVisible, outside]

theorem only_player_concedes (R : Rules) (s : FC) (speaker player : Nat) :
    maySubmit R s speaker (.concede player) = true ↔ speaker = player := by
  simp [maySubmit]

theorem accepted_act_uses_acting_seat (R ctr cpy dest tgt legal X attacked) (s : FC)
    (speaker player source index : Nat) (tappers : List Nat)
    (target : Option (List Tgt)) (accepted : speaker = choiceController s.cc.c.ps.s.g player) :
    controlledStep R ctr cpy dest tgt legal X attacked s speaker (.m (.act player source index tappers) target) =
      lstep R ctr cpy dest tgt legal X attacked s (.m (.act player source index tappers) target) := by
  simp [controlledStep, maySubmit, decidingSeat, accepted]

theorem control_policy_refuses_move (R ctr cpy dest tgt legal X attacked)
    (s : FC) (speaker : Nat) (input : FIn) (policyAllows)
    (refused : controlInputAllowed policyAllows R s input = false) :
    controlledStep R ctr cpy dest tgt legal X attacked s speaker input policyAllows = s := by
  simp [controlledStep, refused]

theorem required_action_blocks_pass (R ctr cpy dest tgt legal X attacked)
    (s : FC) (speaker policy : Nat) (policyAllows)
    (active : choicePolicy s.cc.c.ps.s.g s.cc.c.ps.holder = some policy)
    (refused : policyAllows policy s.cc.c.ps.s.g s.cc.c.ps.holder (.m .pass none) = false) :
    controlledStep R ctr cpy dest tgt legal X attacked s speaker (.m .pass none) policyAllows = s := by
  apply control_policy_refuses_move
  simp [controlInputAllowed, decidingSeat, active, refused]

end CR.PlayerControlLoop
