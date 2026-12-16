import CR.Bushido
import CR.GameValidStack

/-!
# 702.83 Exalted

Done by Codex (GAPS 305). The declaration logs a separate summary event for a
single distinct attacker (506.5). It occurs before creatures put onto the battlefield
attacking are included in the combat state (508.4).
The caller registers each instance, carries the attacker ID to resolution and
adds the resolved layer-7c modifier to its duration list.
-/
namespace CR.ExaltedGame
open CR.Gm CR.GameValidStack

def pat : GPat := fun o ev => match ev with
  | .attacksAlone _ ap => ap == o.p.ctrl
  | _ => false

def modifier (attacker stamp : Nat) : DEff :=
  CR.Bushido.modifier attacker stamp 1

theorem lone_event_iff (ap a : Nat) (declared : List Nat) :
    CR.Event.attacksAlone a ap ∈ attackEvs ap declared ↔
      CR.Exal.alone declared.eraseDups = some a := by
  cases hs : declared.isEmpty <;> cases h : CR.Exal.alone declared.eraseDups <;>
    simp [attackEvs, hs, h, eq_comm]

theorem declared_lone_event_iff (g : Game) (ap creature player : Nat) (declared : List Nat) :
    CR.Event.attacksAlone creature player ∈ declaredAttackEvs g ap declared ↔
      CR.Exal.alone declared.eraseDups = some creature ∧
        declaringController g ap creature = player := by
  cases sharedTurn : teamTurns g <;>
    cases lone : CR.Exal.alone declared.eraseDups <;>
    cases empty : declared.isEmpty <;>
    simp [declaredAttackEvs, declaringController, attackEvs, sharedTurn, lone, empty, eq_comm] <;>
    intro same <;> subst creature <;> rfl

theorem declaration_one (ap a : Nat) :
    attackEvs ap [a] = [.attacks a, .attacksAlone a ap, .playerAttacks ap] := by
  simp [attackEvs, CR.Exal.alone, List.eraseDups_cons]

theorem declaration_two (ap a b : Nat) (h : a ≠ b) :
    attackEvs ap [a, b] = [.attacks a, .attacks b, .playerAttacks ap] := by
  simp [attackEvs, CR.Exal.alone, List.eraseDups_cons, Ne.symm h]

theorem declarations_no_attack (ap : Nat) : attackEvs ap [] = [] := rfl

theorem same_controller (o : GO) (a : Nat) :
    pat o (.attacksAlone a o.p.ctrl) = true := by simp [pat]

theorem other_controller (o : GO) (a ap : Nat) (h : ap ≠ o.p.ctrl) :
    pat o (.attacksAlone a ap) = false := by simp [pat, h]

theorem individual_attack_quiet (o : GO) (a : Nat) : pat o (.attacks a) = false := rfl

theorem bonus (base : Nat → Int × Int) (attacker stamp : Nat) :
    ptOf base (live [modifier attacker stamp]) attacker =
      ((base attacker).1 + 1, (base attacker).2 + 1) :=
  CR.Bushido.bonus base attacker stamp 1

theorem expires (ds : List DEff) (attacker stamp : Nat) :
    endEot (ds ++ [modifier attacker stamp]) = endEot ds :=
  CR.Bushido.expires ds attacker stamp 1

theorem instances (k : Nat) : (kwPats (List.replicate k (.trig pat))).length = k :=
  kwPats_replicate pat k

end CR.ExaltedGame
