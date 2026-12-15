import CR.GameValidStack
import CR.ExtraPhases

/-!
# 508.3b/d/e Player and attack target triggers

Done by Codex (GAPS 305). A declaration produces one summary event naming
the active player when at least one creature is declared. A creature already put
onto the battlefield attacking contributes no declared attacker.
An attack on a particular player emits its own event for that pair of players;
planeswalkers and battles do not count towards it.
Each player, planeswalker or battle attacked by one or more declared attackers
also gets one attacked-target event of its own.
-/
namespace CR.PlayerAttacks
open CR.Gm CR.GameValidStack

def pat (player : Nat) : GPat := fun _ ev => match ev with
  | .playerAttacks ap => ap == player
  | _ => false

def whenYouAttack : GPat := fun o => pat o.p.ctrl o

theorem count (player ap : Nat) (declared : List Nat) :
    (attackEvs ap declared).count (.playerAttacks player) =
      if declared ≠ [] ∧ ap = player then 1 else 0 := by
  have hnone : (.playerAttacks player : CR.Event) ∉
      declared.eraseDups.map CR.Event.attacks := by simp
  have hAlone : (.playerAttacks player : CR.Event) ∉
      (CR.Exal.alone declared.eraseDups).toList.map (fun a => .attacksAlone a ap) := by
    cases CR.Exal.alone declared.eraseDups <;> simp
  rw [attackEvs, List.count_append, List.count_append,
    List.count_eq_zero_of_not_mem hnone, List.count_eq_zero_of_not_mem hAlone]
  cases declared with
  | nil => simp
  | cons a tail =>
    by_cases h : ap = player
    · simp [h]
    · have hEvent : (.playerAttacks player : CR.Event) ∉ [.playerAttacks ap] := by
        simp [Ne.symm h]
      simp [h, List.count_eq_zero_of_not_mem hEvent]

theorem triggers_controller (o : GO) : whenYouAttack o (.playerAttacks o.p.ctrl) = true := by
  simp [whenYouAttack, pat]

theorem individual_attack_quiet (o : GO) (a : Nat) : whenYouAttack o (.attacks a) = false := rfl

def attacksPlayer (attacker defender : Nat) : GPat := fun _ ev => match ev with
  | .playerAttacksPlayer ap dp => ap == attacker && dp == defender
  | _ => false

theorem direct_target_iff (ap dp : Nat) (declared : List Nat) (target : Nat → CR.ATgt) :
    CR.Event.playerAttacksPlayer ap dp ∈ attackPlayerEvs ap declared target ↔
      ∃ a ∈ declared, target a = .pl dp := by
  unfold attackPlayerEvs
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    have hpd : p = dp := (CR.Event.playerAttacksPlayer.inj he).2
    subst p
    obtain ⟨a, ha, hd⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hp)
    exact ⟨a, ha, by cases ht : target a <;> simp_all [directPlayer]⟩
  · rintro ⟨a, ha, ht⟩
    exact List.mem_map.mpr ⟨dp, List.mem_eraseDups.mpr
      (List.mem_filterMap.mpr ⟨a, ha, by simp [ht, directPlayer]⟩), rfl⟩

theorem shared_target (ap dp a b : Nat) (target : Nat → CR.ATgt)
    (ha : target a = .pl dp) (hb : target b = .pl dp) :
    attackPlayerEvs ap [a, b] target = [.playerAttacksPlayer ap dp] := by
  simp [attackPlayerEvs, ha, hb, directPlayer, List.eraseDups_cons]

theorem permanent_targets_quiet (ap a b pw bt : Nat) (target : Nat → CR.ATgt)
    (ha : target a = .pw pw) (hb : target b = .battle bt) :
    attackPlayerEvs ap [a, b] target = [] := by
  simp [attackPlayerEvs, ha, hb, directPlayer]

def whenAttacked (t : CR.ATgt) : GPat := fun _ ev => match ev with
  | .targetAttacked actual => actual == t
  | _ => false

theorem attacked_target_iff (t : CR.ATgt) (declared : List Nat) (target : Nat → CR.ATgt) :
    CR.Event.targetAttacked t ∈ attackedTargetEvs declared target ↔
      ∃ a ∈ declared, target a = t := by
  simp [attackedTargetEvs, List.mem_map]

theorem one_event_per_shared_target (a b : Nat) (t : CR.ATgt) (target : Nat → CR.ATgt)
    (ha : target a = t) (hb : target b = t) :
    attackedTargetEvs [a, b] target = [.targetAttacked t] := by
  simp [attackedTargetEvs, ha, hb, List.eraseDups_cons]

theorem target_kinds_stay_distinct (o : GO) (i : Nat) :
    whenAttacked (.pl i) o (.targetAttacked (.pw i)) = false ∧
    whenAttacked (.pw i) o (.targetAttacked (.battle i)) = false := by
  simp [whenAttacked]

/-- 508.3a: an individual creature attacks the stated target. -/
def creatureAttacks (creature : Nat) (t : CR.ATgt) : GPat := fun _ ev => match ev with
  | .creatureAttacksTarget a _ actual => a == creature && actual == t
  | _ => false

/-- 508.3c: a player attacks with the stated creature, regardless of its target. -/
def playerAttacksWith (player creature : Nat) : GPat := fun _ ev => match ev with
  | .creatureAttacksTarget a ap _ => ap == player && a == creature
  | _ => false

/-- Trigger pattern for a creature declared as the only attacker of a given player. -/
def whenAttacksPlayerAlone (creature defender : Nat) : GPat := fun _ event =>
  event == .ext attacksPlayerAloneTag [Int.ofNat creature, Int.ofNat defender]

example (source : GO) :
    (attacksPlayerAloneEvs [11, 12, 13] (fun id =>
      if id = 11 then .pl 1 else if id = 12 then .pw 1 else .pl 2)).any
      (whenAttacksPlayerAlone 11 1 source) = true := rfl

example (source : GO) :
    (attacksPlayerAloneEvs [11, 12] (fun _ => .pl 1)).any
      (whenAttacksPlayerAlone 11 1 source) = false := rfl

/-- 506.6: read a combat's declaration events and count only creatures
declared directly against the specified player. -/
def attacksPlayerAlone (events : List CR.Event) (creature defender : Nat) : Bool :=
  let declared := events.filterMap fun
    | .creatureAttacksTarget attacker _ (.pl player) => some (attacker, player)
    | _ => none
  CR.ExtraPhases.alone declared creature defender

theorem attacksPlayerAlone_other_targets (a b ap defender other : Nat)
    (different : other ≠ defender) :
    attacksPlayerAlone
      (creatureAttackEvs ap [a, b] (fun id => if id = a then .pl defender else .pl other))
      a defender = true := by
  by_cases same : a = b
  · subst b
    simp [attacksPlayerAlone, creatureAttackEvs, CR.ExtraPhases.alone, List.eraseDups_cons]
  · simp [attacksPlayerAlone, creatureAttackEvs, CR.ExtraPhases.alone, List.eraseDups_cons,
      same, Ne.symm same, different]

example : attacksPlayerAlone
    (creatureAttackEvs 0 [11, 12, 13] (fun id =>
      if id = 11 then .pl 1 else if id = 12 then .pw 1 else .battle 1)) 11 1 = true := by decide

example : attacksPlayerAlone
    (creatureAttackEvs 0 [11, 12] (fun _ => .pl 1)) 11 1 = false := by decide

example : attacksPlayerAlone [.attacks 11, .targetAttacked (.pl 1)] 11 1 = false := by decide

theorem creature_event_iff (a ap : Nat) (t : CR.ATgt) (declared : List Nat) (target : Nat → CR.ATgt) :
    CR.Event.creatureAttacksTarget a ap t ∈ creatureAttackEvs ap declared target ↔
      a ∈ declared ∧ target a = t := by
  simp [creatureAttackEvs, List.mem_map, and_comm, eq_comm]
  constructor
  · rintro ⟨x, ⟨hx, ht⟩, hm⟩
    subst x
    exact ⟨ht, hm⟩
  · exact fun h => ⟨a, ⟨rfl, h.1⟩, h.2⟩

theorem one_event_per_creature (a ap : Nat) (target : Nat → CR.ATgt) :
    creatureAttackEvs ap [a, a] target = [.creatureAttacksTarget a ap (target a)] := by
  simp [creatureAttackEvs, List.eraseDups_cons]

theorem matches_declaration (o : GO) (a ap : Nat) (t : CR.ATgt) :
    creatureAttacks a t o (.creatureAttacksTarget a ap t) = true ∧
      playerAttacksWith ap a o (.creatureAttacksTarget a ap t) = true := by
  simp [creatureAttacks, playerAttacksWith]

end CR.PlayerAttacks
