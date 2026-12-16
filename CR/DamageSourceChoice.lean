import CR.GameValidStackP5
import CR.ReplGame

namespace CR.DamageSourceChoice
open CR CR.Gm CR.GameValid CR.GameValidStack

private def targetNames (source : Nat) : Tgt → Bool
  | .obj id => id == source
  | .pl _ => false

/-- Use only fields that name objects. A player selector sharing
the same numeric value does not make an object a legal source. -/
def replacementNamesObject (r : ReplGame.RRow) (source : Nat) : Bool :=
  let id : Int := source
  (([0, 2, 6, 7, 11, 12, 13, 15, 17, 19] : List Nat).contains r.pat && r.a == id) ||
  (([0, 1, 10, 17, 18] : List Nat).contains r.pat && r.b == id) ||
  (r.act == 3 && r.y != 1 && r.x == id) ||
  (r.act == 12 && r.x == id)

/-- Objects named by live stack entries, delayed abilities and waiting
damage replacement rows remain available even after changing zones. -/
def referenced (s : WG) (g : Game) (source : Nat) : Bool :=
  (s.etg.any fun (_, key, targets) => s.stack.contains key && targets.any (targetNames source)) ||
  (g.drefs.any fun (key, id, _) => s.stack.contains key && id == source) ||
  ((s.dels ++ g.dnew).any fun d => d.alive g && d.ref.any (fun ref => ref.1 == source)) ||
  ((g.ext ReplGame.rTag).filterMap ReplGame.parse).any fun row =>
    ReplGame.alive g row && replacementNamesObject row source

/-- A source may be chosen without having any means of dealing damage. -/
def eligible (s : WG) (g : Game) (spellRefs : List Nat) (source : Nat) : Bool :=
  (objById g source).any (fun o =>
    onBf o || o.zone == .stack || (o.zone == .command && !downNow g o.p.id)) ||
  referenced s g source || spellRefs.contains source

/-- 801.5a: with limited influence, the chosen damage source
must be observable by the player making the choice. -/
def eligibleForPlayer (s : WG) (g : Game) (player : Nat) (spellRefs : List Nat) (source : Nat) : Bool :=
  eligible s g spellRefs source &&
    ((combatRange g player).isNone ||
      (ReplGame.damageObjectController g source).any (combatSeatInRange g player))

theorem eligibleForPlayer_without_range (s : WG) (g : Game) (player source : Nat)
    (spellRefs : List Nat) (unlimited : combatRange g player = none) :
    eligibleForPlayer s g player spellRefs source = eligible s g spellRefs source := by
  simp [eligibleForPlayer, unlimited]

/-- The effect's proposal names candidate identities. The actual
resolution checks availability before installing the shield. -/
def chooseShieldSource (s : WG) (player key : Nat) (candidates spellRefs : List Nat)
    (recipient : Tgt) (types colors : Nat) (amount : Option Nat) (thisTurn : Bool) : EffI :=
  .choose player key false candidates.length candidates.length
    (fun g choice => candidates[choice]?.any (eligibleForPlayer s g player spellRefs))
    (fun choice => match candidates[choice]? with
      | some source => ReplGame.chosenDamageShield recipient source types colors amount thisTurn (some player)
      | none => .prims 0 [])

theorem replacement_reference_eligible (s : WG) (g : Game) (spellRefs : List Nat)
    (source : Nat) (row : ReplGame.RRow)
    (registered : row ∈ ((g.ext ReplGame.rTag).filterMap ReplGame.parse))
    (alive : ReplGame.alive g row = true) (named : replacementNamesObject row source = true) :
    eligible s g spellRefs source = true := by
  have found : (((g.ext ReplGame.rTag).filterMap ReplGame.parse).any fun candidate =>
      ReplGame.alive g candidate && replacementNamesObject candidate source) = true :=
    List.any_eq_true.mpr ⟨row, registered, Bool.and_eq_true_iff.mpr ⟨alive, named⟩⟩
  simp [eligible, referenced, found]

theorem permanent_is_eligible (s : WG) (g : Game) (spellRefs : List Nat) (source : Nat) (o : GO)
    (found : objById g source = some o) (field : onBf o = true) :
    eligible s g spellRefs source = true := by
  simp [eligible, found, field]

theorem stack_card_is_eligible (s : WG) (g : Game) (spellRefs : List Nat) (source : Nat) (o : GO)
    (found : objById g source = some o) (stack : o.zone = .stack) :
    eligible s g spellRefs source = true := by
  simp [eligible, found, stack]

theorem chosen_shield_installed (s : WG) (g : Game) (player key source choice : Nat)
    (candidates spellRefs : List Nat) (recipient : Tgt) (types colors : Nat)
    (amount : Option Nat) (thisTurn : Bool)
    (selected : pickC g player key false candidates.length candidates.length
      (fun g choice => candidates[choice]?.any (eligibleForPlayer s g player spellRefs)) = choice)
    (found : candidates[choice]? = some source) :
    (chooseShieldSource s player key candidates spellRefs recipient types colors amount thisTurn).run g =
      (ReplGame.chosenDamageShield recipient source types colors amount thisTurn (some player)).run g := by
  simp only [chooseShieldSource, EffI.run]
  rw [selected, found]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let source (id controller : Nat) : GO :=
    { owner := controller, zone := .battlefield
      p := { id, ctrl := controller, name := id, tough := 1, damage := 0, dt := false, legend := false } }
  let game := withCombatRanges
    { objs := [source 10 2, source 11 1], pls := List.replicate 4 player, fresh := 12 }
    (fun _ => some 1)
  let effect := chooseShieldSource { g := game } 0 0 [10, 11] [] (.pl 0) 0 0 (some 3) true
  let recorded := ((effect.run game).ext ReplGame.rTag).head?.bind ReplGame.parse
  recorded.map (fun row => (row.b, row.controller)) == some (11, some 0)

end CR.DamageSourceChoice
