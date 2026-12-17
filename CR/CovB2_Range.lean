import CR.MultiR102
import CR.EffWinLose
/-!
# B2 (801, limited range of influence) on the effect side

MultiR102 gates the loop's INPUTS by range (targets, attacks, activations). This module gives the
effect side over the real `EffI.run`, built only from existing effect constructors (look/seq/prims/
attach/lose/book), so every loop invariant already holds for them:

* `rg c e`      801.10: a part of an effect runs only if its object/player is in its controller's
                range AT THE TIME that part happens (read with `EffI.look`); otherwise it does nothing.
* `primsR`      801.10: a primitive list, each part guarded; the rest works normally (`primsR_cons`);
                with the option off it is the old `runPrims` (`primsR_off`).
* `attachR`     801.8/801.9: attaching an Aura/Equipment/Fortification to an object outside the
                controller's range does nothing. State-based actions also check existing attachments.
* `winR`        801.14: "pl wins" = pl's opponents within pl's range lose; others are untouched.
* `drawR`       801.15: the game is a draw for the controller and everyone in its range; they leave
                (lost flag + the 104.4c draw record, EffWinLose.drawTag); everyone else plays on.
-/
namespace CR.CovB2_Range
open CR CR.Gm CR.GameValid CR.MultiR102 CR.EffWinLose CR.GameValidStack

private theorem scopedDraw_combatRangeRing (who : Game → List Nat) (n : Nat) (g : Game) :
    combatRangeRing n ((scopedDrawE who).run g) = combatRangeRing n g := by
  have live : liveP ((scopedDrawE who).run g) = liveP g := rfl
  have rows : ((scopedDrawE who).run g).ext combatRangeTag = g.ext combatRangeTag := rfl
  have seating : liveCombatRangeRing n ((scopedDrawE who).run g) = liveCombatRangeRing n g := by
    change (List.range n).filter (liveP ((scopedDrawE who).run g)) =
      (List.range n).filter (liveP g)
    rw [live]
  simp only [combatRangeRing, rows, seating]


/-- 801.2c: a stored seating snapshot is independent of subsequent
changes to individual player records or the number of live players. -/
theorem frozen_range_seating (g : Game) (players : List SB.Pl) (n : Nat)
    (seating : List Nat) (rows : List (List Int))
    (snapshot : g.ext combatRangeTag = (-1 :: seating.map Int.ofNat) :: rows) :
    combatRangeRing n { g with pls := players } = seating := by
  simp [combatRangeRing, snapshot, Function.comp_def, -combatRangeTag]

/-- guard: run `e` only if `c` holds in the game as the part resolves -/
def rg (c : Game → Bool) (e : EffI) : EffI :=
  .look (fun g => if c g then 1 else 0) (fun b => if b = 1 then e else .prims 0 [])

theorem rg_in (c : Game → Bool) (e : EffI) (g : Game) (h : c g = true) : (rg c e).run g = e.run g := by
  simp [rg, EffI.run, h]

theorem rg_out (c : Game → Bool) (e : EffI) (g : Game) (h : c g = false) : (rg c e).run g = g := by
  simp [rg, EffI.run, h, runPrims]

/-- 801.2d/801.10: the object or player a primitive affects is in range of controller a -/
def pIn (M : MP) (n : Nat) (a : Nat) (g : Game) : Prim → Bool
  | .dmg t _ => objIn M n g a t
  | .dmgPl pl _ _ => inR M n g a pl
  | .plus t _ => objIn M n g a t
  | .minus t _ => objIn M n g a t
  | .life pl _ => inR M n g a pl
  | .poison pl _ => inR M n g a pl
  | .ctr t _ _ => objIn M n g a t
  | .unctr t _ _ => objIn M n g a t
  | .loy t _ => objIn M n g a t
  | .heal t _ => objIn M n g a t

def primsR (M : MP) (n a src : Nat) : List Prim → EffI
  | [] => .prims src []
  | p :: ps => .seq (rg (fun g => pIn M n a g p) (.prims src [p])) (primsR M n a src ps)

/-- THEOREM (801.10): each part is checked as it happens: an in-range part is the ordinary
primitive, an out-of-range part does nothing, and the rest of the effect works normally -/
theorem primsR_cons (M : MP) (n a src : Nat) (p : Prim) (ps : List Prim) (g : Game) :
    (primsR M n a src (p :: ps)).run g =
      (primsR M n a src ps).run (if pIn M n a g p then prim src g p else g) := by
  cases h : pIn M n a g p
  · have e := rg_out (fun g => pIn M n a g p) (.prims src [p]) g h
    simp only [primsR, EffI.run]; rw [e]; simp [h]
  · have e := rg_in (fun g => pIn M n a g p) (.prims src [p]) g h
    simp only [primsR, EffI.run]; rw [e]; simp [h, EffI.run, runPrims]

/-- THEOREM (801.10): a part aimed at a player outside the controller's range does nothing -/
theorem out_pl_noop (M : MP) (n a src : Nat) (p : Prim) (g : Game) (h : pIn M n a g p = false) :
    (primsR M n a src [p]).run g = g := by
  rw [primsR_cons, h]; simp [primsR, EffI.run, runPrims]

/-- with the option off every part is in range -/
theorem pIn_off (M : MP) (n a : Nat) (g : Game) (p : Prim) (hM : M.rng a = none)
    (hc : ∀ t, ctrlOf g t ≠ none) : pIn M n a g p = true := by
  have hr : ∀ q, inR M n g a q = true := fun q => by simp [inR, hM]
  have ho : ∀ t, objIn M n g a t = true := fun t => by
    unfold objIn; cases e : ctrlOf g t with
    | none => exact absurd e (hc t)
    | some c => exact hr c
  cases p <;> simp [pIn, hr, ho]

/-- THEOREM (801.1/801.10): a player without a limited range: a part aimed at a player is the old
primitive -/
theorem pl_part_off (M : MP) (n a src pl k : Nat) (cmb : Bool) (g : Game) (hM : M.rng a = none) :
    (primsR M n a src [.dmgPl pl k cmb]).run g = prim src g (.dmgPl pl k cmb) ∧
    (∀ d : Int, (primsR M n a src [.life pl d]).run g = prim src g (.life pl d)) := by
  have hr : inR M n g a pl = true := by simp [inR, hM]
  refine ⟨?_, fun d => ?_⟩ <;> rw [primsR_cons] <;> simp [pIn, hr, primsR, EffI.run, runPrims]

/-- 801.8/801.9: attach only to an object in the controller's range -/
def attachR (M : MP) (n a src t : Nat) : EffI := rg (fun g => objIn M n g a t) (.attach src t)

/-- THEOREM (801.8/801.9): an Aura, Equipment or Fortification can't become attached to an object
outside its controller's range: the attach does nothing; in range it is the ordinary attach -/
theorem attachR_out (M : MP) (n a src t : Nat) (g : Game) (h : objIn M n g a t = false) :
    (attachR M n a src t).run g = g := rg_out _ _ _ h
theorem attachR_in (M : MP) (n a src t : Nat) (g : Game) (h : objIn M n g a t = true) :
    (attachR M n a src t).run g = attachG g src t := rg_in _ _ _ h

theorem out_of_range_aura_dies (g : Game) (aura host : GO)
    (source : objById g aura.p.id = some aura) (target : objById g host.p.id = some host)
    (auraType : aura.p.aura = true) (enchanted : aura.p.attached = some host.p.id)
    (outside : attachmentHostInRange g aura.p host.p = false) :
    SB.dies (bfView g) aura.p = true := by
  have denied : (bfView g).shield host.p.id aura.p.id = true := by
    change shieldAtt g host.p.id aura.p.id = true
    simp [shieldAtt, source, target, outside]
  simp [SB.dies, auraType, enchanted, denied]

theorem out_of_range_player_aura_dies (g : Game) (aura : GO) (player : Nat)
    (source : objById g aura.p.id = some aura) (auraType : aura.p.aura = true)
    (noPermanent : aura.p.attached = none) (enchanted : aura.p.attachedPl = some player)
    (outside : combatSeatInRange g aura.p.ctrl player = false) :
    SB.dies (bfView g) aura.p = true := by
  have denied : (bfView g).shieldPl player aura.p.id = true := by
    change shieldPlAtt g player aura.p.id = true
    simp [shieldPlAtt, source, outside]
  simp [SB.dies, auraType, noPermanent, enchanted, denied]

theorem out_of_range_equipment_unattaches (g : Game) (equipment host : GO)
    (source : objById g equipment.p.id = some equipment) (target : objById g host.p.id = some host)
    (notAura : equipment.p.aura = false) (attached : equipment.p.attached = some host.p.id)
    (outside : attachmentHostInRange g equipment.p host.p = false) :
    SB.unatt (bfView g) equipment.p = true := by
  have denied : (bfView g).shield host.p.id equipment.p.id = true := by
    change shieldAtt g host.p.id equipment.p.id = true
    simp [shieldAtt, source, target, outside]
  simp [SB.unatt, notAura, attached, denied]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let host : GO := {
    owner := 2
    zone := .battlefield
    p := { id := 10, ctrl := 2, name := 10, tough := 3, damage := 0, dt := false,
           legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }
  let aura : GO := {
    zone := .battlefield
    p := { id := 11, ctrl := 0, name := 11, tough := 0, damage := 0, dt := false,
           legend := false, aura := true, attached := some 10 } }
  let equipment := { aura with p.id := 12, p.aura := false, p.subs := [subEquipment] }
  let board : Game := { objs := [host, aura, equipment], pls := List.replicate 4 player, fresh := 13 }
  let configured := withCombatRanges board (fun _ => some 1)
  let result := Gm.step configured
  let unattached := { configured with objs := [host, { aura with p.attached := none }] }
  let putFromHand := { unattached with
    objs := [host, { aura with zone := .hand, p.attached := none }] }
  result.sevs.contains (.zone 11 13 .battlefield .graveyard) &&
    result.sevs.contains (.unattached 12 10) &&
    (objById result 12).any (fun o => onBf o && o.p.attached.isNone) &&
    (objById ((EffI.attach 11 10).run unattached) 11).any (fun o => o.p.attached.isNone) &&
    (objById (putOnto putFromHand 11 10) 11).any (fun o => o.zone == .hand)

private def triggerObserver (id controller : Nat) : GO :=
  { owner := controller, zone := .battlefield
    p := { id, ctrl := controller, name := id, tough := 3, damage := 0, dt := false,
           legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }

private def observerBoard : Game :=
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  withCombatRanges
    { objs := [triggerObserver 10 0, triggerObserver 11 1, triggerObserver 12 2]
      pls := List.replicate 4 player, fresh := 13 } (fun _ => some 1)

/-- 801.12: the canonical SBA view compares world permanents using
the influence of the permanent whose survival is being checked. -/
theorem world_range_uses_permanent (g : Game) (first second : SB.Perm) :
    (bfView g).worldInRange first.ctrl second =
      battlefieldPermanentInRange g first.ctrl second := rfl

#guard
  let older := { triggerObserver 10 0 with p.worldTs := some 1 }
  let distant := { triggerObserver 12 2 with p.worldTs := some 2 }
  let nearby := { triggerObserver 11 1 with p.worldTs := some 2 }
  let apart := Gm.step { observerBoard with objs := [older, distant] }
  let adjacent := Gm.step { observerBoard with objs := [older, nearby] }
  (objById apart 10).any onBf && (objById apart 12).any onBf &&
    adjacent.sevs.contains (.zone 10 13 .battlefield .graveyard) &&
    (objById adjacent 11).any onBf

#guard
  let recognize (o : GO) : List GPat := if o.p.id == 10 then
    [fun _ event => event == .becomesBlocked 11, fun _ event => event == .blocks 12 11] else []
  let triggered := collect recognize observerBoard observerBoard [.becomesBlocked 11, .blocks 12 11]
  triggered.map (·.ab) == [(10, 2)]

#guard
  let source := triggerObserver 10 0
  let faced := { source with p.kwp := [(900, 0)] }
  let row : KT := { flag := 900, zone := .battlefield
                    pat := fun _ _ _ _ => some 11 }
  let game := { observerBoard with
    objs := faced :: observerBoard.objs.drop 1, kwT := [row] }
  let triggered := collect (fun _ => []) game game [.becomesBlocked 11, .blocks 12 11]
  triggered.map (·.ab) == [(10, kwKey 0 0 0 11)]

#guard
  let moved := { triggerObserver 11 0 with owner := 2 }
  let before := { observerBoard with objs := [triggerObserver 10 0, moved, triggerObserver 12 2] }
  let after := { before with objs := [triggerObserver 10 0,
    { moved with zone := .graveyard, p.id := 13, p.ctrl := 2 }, triggerObserver 12 2] }
  let recognize (o : GO) : List GPat := if o.p.id == 10 || o.p.id == 12 then
    [fun _ event => event == .zone 11 13 .battlefield .graveyard] else []
  (collect recognize before after [.zone 11 13 .battlefield .graveyard]).map (·.ab) ==
    [(10, 2)]

/-- The battlefield objects observable by an effect from the given seat. -/
def rangedBattlefield (g : Game) (controller : Nat) : List GO :=
  g.objs.filter fun o =>
    onBf o && battlefieldPermanentInRange g controller { o.p with ctrl := ctlLive g o }

theorem mem_rangedBattlefield (g : Game) (controller : Nat) (o : GO) :
    o ∈ rangedBattlefield g controller ↔
      o ∈ g.objs ∧ onBf o = true ∧
        battlefieldPermanentInRange g controller { o.p with ctrl := ctlLive g o } = true := by
  simp [rangedBattlefield, Bool.and_eq_true]

/-- 801.11: an effect reads a count from its controller's observable
battlefield at the moment that part resolves. -/
def lookRangedBattlefieldCount (controller : Nat) (includeObject : GO → Bool)
    (continuation : Nat → EffI) : EffI :=
  .look (fun g => ((rangedBattlefield g controller).filter includeObject).length) continuation

theorem look_ranged_battlefield_count (g : Game) (controller : Nat) (includeObject : GO → Bool)
    (continuation : Nat → EffI) :
    (lookRangedBattlefieldCount controller includeObject continuation).run g =
      (continuation ((rangedBattlefield g controller).filter includeObject).length).run g := rfl

#guard
  let gain (count : Nat) : EffI := .prims 10 [.life 0 (count : Int)]
  let resolved := (lookRangedBattlefieldCount 0 (fun o => o.p.isCreature) gain).run observerBoard
  (resolved.pls[0]?).map (·.life) == some 22

#guard
  let battle := { triggerObserver 12 2 with
    p.ctype := 2 ^ SB.CT.battle, p.siege := true, p.defense := 5 }
  let inherited := { observerBoard with objs := [triggerObserver 10 0, triggerObserver 11 1, battle] }
  let withProtector := setBattleProtector inherited 12 1
  let count := lookRangedBattlefieldCount 0 (fun o => o.p.hasType SB.CT.battle)
    (fun n => .prims 0 [.life 0 (Int.ofNat n)])
  ((count.run inherited).pls[0]?).map (·.life) == some 20 &&
    ((count.run withProtector).pls[0]?).map (·.life) == some 21

/-- 801.13a: check the output of a primitive replacement against the
original effect controller's range. Applying a replacement still writes back
its uses even if the rewritten instruction cannot affect its recipient. -/
def replaceRangedPrimitive (options : MP) (seats controller source : Nat) (primitive : Prim) : EffI :=
  let inRange := fun part g => pIn options seats controller g part
  let put := fun src part => rg (inRange part) (.primsK src [part])
  rg (inRange primitive) (ReplGame.evT (fun _ => some (.prim source primitive))
    (fun event => match event with
      | .prim src part => put src part
      | _ => .prims source [])
    (.primsK source [primitive]))

theorem replaced_primitive_outside (options : MP) (seats controller source : Nat)
    (g : Game) (original redirected : Prim)
    (inside : pIn options seats controller g original = true)
    (result : ReplGame.replG g (.prim source original) = some (.prim source redirected))
    (changed : ReplGame.enc (.prim source redirected) ≠ ReplGame.enc (.prim source original))
    (outside : pIn options seats controller
      (ReplGame.wbF (fun _ => some (.prim source original)) g) redirected = false) :
    (replaceRangedPrimitive options seats controller source original).run g =
      ReplGame.wbF (fun _ => some (.prim source original)) g := by
  unfold replaceRangedPrimitive
  rw [rg_in _ _ _ inside, ReplGame.evT_run]
  simp only [result, changed, if_false]
  exact rg_out _ _ _ outside

#guard
  let redirectTo (seat : Nat) : Game :=
    { observerBoard with ext := fun tag => if tag == ReplGame.rTag then
        [[-1, 0, 1, 1, 10, 0, 3, (seat : Int), 1, -1, 0]]
      else observerBoard.ext tag }
  let options : MP := { rng := fun _ => some 1 }
  let damage := replaceRangedPrimitive options 4 0 10 (.dmgPl 1 3 false)
  let following := replaceRangedPrimitive options 4 0 10 (.life 0 2)
  let effect := EffI.seq damage following
  ((effect.run (redirectTo 2)).pls.map (·.life) == [22, 20, 20, 20]) &&
    ((effect.run (redirectTo 3)).pls.map (·.life) == [22, 20, 20, 17])

/-- A prevention row outside its permitted range is excluded by the
actual replacement candidate filter. -/
theorem prevention_outside_range (g : Game) (tag : Nat) (row : ReplGame.RRow) (event : ReplOne.REv)
    (outside : ReplGame.preventionInRange g row event = false) :
    (ReplGame.rowRep g tag row).applies event = false := by
  simp [ReplGame.rowRep, outside]

#guard
  let setShield (recipient source : Int) : Game :=
    { observerBoard with ext := fun tag => if tag == ReplGame.rTag then
        [[10, 0, 1, recipient, source, 0, 0, 0, 0, -1, 0]]
      else observerBoard.ext tag }
  let incoming : ReplOne.REv := .prim 12 (.dmgPl 0 3 false)
  let outgoing : ReplOne.REv := .prim 11 (.dmgPl 2 3 false)
  (ReplGame.replG (setShield 0 (-1)) incoming).isNone &&
    (ReplGame.replG (setShield (-1) 12) incoming).isSome &&
    (ReplGame.replG (setShield (-1) (-1)) incoming).isSome &&
    (ReplGame.replG (setShield (-1) (-1)) outgoing).isSome &&
    (ReplGame.replG (setShield (-1) 11) outgoing).isNone

#guard
  let shield (controller : Nat) :=
    (ReplGame.chosenDamageShield (.pl 0) 12 0 0 (some 3) true (some controller)).run observerBoard
  let damage : ReplOne.REv := .prim 12 (.dmgPl 0 1 false)
  let outside := shield 0
  let inside := shield 1
  let spent := ReplGame.wbG (ReplGame.traceG inside damage) inside
  let remaining := (spent.ext ReplGame.rTag).head?.bind ReplGame.parse
  (ReplGame.replG outside damage).isSome &&
    (ReplGame.replG inside damage).isNone &&
    (remaining.map (fun row => (row.controller, row.x)) == some (some 1, 2)) &&
    (ReplGame.replG spent damage).isNone

#guard
  let warded := { triggerObserver 10 0 with p.kwp := [(SB.Flag.ward, 2)] }
  let game := { observerBoard with objs := warded :: observerBoard.objs.drop 1 }
  let watch (o : GO) : List GPat := if o.p.id == 10 then
    [fun _ event => event == .cast 12 12 2, fun _ event => event == .cast 11 11 1] else []
  let casts := collect watch game game [.cast 12 12 2, .cast 11 11 1]
  let distantWard := collect (fun _ => []) game game [.target 12 10 2 0]
  let nearbyWard := collect (fun _ => []) game game [.target 11 10 1 0]
  (casts.map (·.ab) == [(10, 4)]) && distantWard.isEmpty &&
    (nearbyWard.map (·.ab) == [(10, wardKey (ecode (11, 0)) 2)])

#guard
  let source := triggerObserver 10 0
  let plane := { source with zone := .command, p.ctype := 2 ^ SB.CT.plane }
  let phenomenon := { source with zone := .command, p.ctype := 2 ^ SB.CT.phenomenon }
  let scheme := { source with zone := .command, p.ctype := 2 ^ SB.CT.scheme }
  let withSource := fun o => { observerBoard with objs := o :: observerBoard.objs.drop 1 }
  let watch (o : GO) : List GPat := if o.p.id == 10 then [fun _ _ => true] else []
  let observe := fun game => (collect watch game game [.cast 12 12 2]).map (·.ab)
  let configure := fun (game : Game) =>
    { game with ext := fun tag => if tag == planeswalkingRowTag then [[0]] else game.ext tag }
  (observe (configure (withSource plane)) == [(10, 2)]) &&
    (observe (configure (withSource phenomenon)) == [(10, 2)]) &&
    (observe (configure (withSource scheme))).isEmpty && (observe (withSource plane)).isEmpty &&
    (observe (setGrandMelee (configure (withSource plane)))).isEmpty

#guard
  let game : Game :=
    { observerBoard with ext := fun tag => if tag == ReplGame.rTag then
        [[-1, 0, 1, 1, 12, 0, 3, 2, 1, -1, 0]]
      else observerBoard.ext tag }
  let entry := (12, 2)
  let state : GameValidAll.FC :=
    { pos := ⟨1, 3, .main1⟩
      cc := { c := { pools := List.replicate 4 {}
                     ps := { active := 3, holder := 3, passes := 0
                             s := { g := game, stack := [entry], etg := [(1, entry, [])]
                                    eControllers := [(1, 0)] } } } } }
  let rules : Rules :=
    { table := ⟨4, by decide⟩, abil := fun _ => []
      eff := fun _ => .prims 12 [.dmgPl 1 3 false, .life 2 2, .life 0 2]
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false
      ab := fun _ => [], mab := fun _ => [], main := true }
  let limited := (GameValidAll.effLoop state rules entry).run game
  let ordinary := withCombatRanges game (fun _ => none)
  let ordinaryState := { state with cc.c.ps.s.g := ordinary }
  let unbounded := (GameValidAll.effLoop ordinaryState rules entry).run ordinary
  limited.pls.map (·.life) == [22, 20, 20, 20] &&
    unbounded.pls.map (·.life) == [22, 20, 19, 20]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let battle := { triggerObserver 13 2 with
    p.ctype := 2 ^ SB.CT.battle, p.siege := true, p.defense := 5 }
  let game := withCombatRanges
    { objs := battle :: observerBoard.objs, pls := List.replicate 5 player, fresh := 14 }
    (fun _ => some 1)
  let entry := (10, 2)
  let state (protector : Nat) : GameValidAll.FC :=
    { pos := ⟨1, 0, .main1⟩
      cc := { prot := fun battle => if battle == 13 then some protector else none
              c := { pools := List.replicate 5 {}
                     ps := { active := 0, holder := 0, passes := 0
                             s := { g := game, stack := [entry], etg := [(1, entry, [])]
                                    eControllers := [(1, 0)] } } } } }
  let damage := EffI.prims 10 [.dmg 13 2]
  let near := (GameValidAll.replaceLoopEffect (state 1) entry damage).run game
  let far := (GameValidAll.replaceLoopEffect (state 3) entry damage).run game
  (objById near 13).map (·.p.defense) == some 3 &&
    (objById far 13).map (·.p.defense) == some 5

#guard
  let action := EffI.seq (.draw 2) (.seq (.tap 12 true) (.seq (.draw 1) (.tap 11 true)))
  let result := (ReplGame.rangedReplacement (fun _ _ => none) 0 action).run observerBoard
  (result.pls.map (·.drewEmpty) == [false, true, false, false]) &&
    ((objById result 12).map (·.p.tapped) == some false) &&
    ((objById result 11).map (·.p.tapped) == some true)

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let host := { triggerObserver 13 2 with
    p.ctype := 2 ^ SB.CT.battle, p.siege := true, p.defense := 5 }
  let aura := { triggerObserver 10 0 with
    p.ctype := 2 ^ SB.CT.enchantment, p.creatureOrBattle := false, p.aura := true }
  let game := withCombatRanges
    { objs := [host, aura], pls := List.replicate 5 player, fresh := 14 } (fun _ => some 1)
  let near := (EffI.attach 10 13).run (setBattleProtector game 13 1)
  let far := (EffI.attach 10 13).run (setBattleProtector game 13 3)
  let invalid := { far with objs := [host, { aura with p.attached := some 13 }] }
  (objById near 10).any (fun o => o.p.attached == some 13) &&
    (objById far 10).any (fun o => o.p.attached.isNone) &&
    (Gm.step invalid).sevs.contains (.zone 10 14 .battlefield .graveyard)

example : (
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let battle := { triggerObserver 13 2 with
    p.ctype := 2 ^ SB.CT.battle, p.siege := true, p.defense := 5 }
  let game := withCombatRanges
    { objs := [battle], pls := [player, player, player, { player with lost := true }, player]
      fresh := 14, picks := fun _ => 1 } (fun _ => some 1)
  let repaired := repairBattleRecords (setBattleProtector game 13 3) (fun id =>
    if id == 13 then some 3 else none)
  recordedBattleProtector repaired 13 == some 1
) = true := by decide

example : (
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let older := { triggerObserver 10 0 with p.worldTs := some 1 }
  let battle := { triggerObserver 13 2 with
    p.ctype := 2 ^ SB.CT.battle, p.siege := true,
    p.defense := 5, p.worldTs := some 2 }
  let board := withCombatRanges
    { objs := [older, battle], pls := List.replicate 5 player, fresh := 14 } (fun _ => some 1)
  let nearby := setBattleProtector board 13 1
  let distant := setBattleProtector board 13 3
  let event := Event.targetAttacked (.battle 13)
  SB.dies (bfView nearby) older.p && !(SB.dies (bfView distant) older.p) &&
    triggerEventInRange nearby older event && !(triggerEventInRange distant older event)
) = true := by decide

/-- 801.14: the players who lose when pl "wins": opponents within pl's range -/
def winWho (M : MP) (n pl : Nat) (g : Game) : List Nat :=
  (List.range g.pls.length).filter fun q => q != pl && M.team q != M.team pl && inR M n g pl q
def winR (M : MP) (n pl : Nat) : EffI := .lose (winWho M n pl)

/-- THEOREM (801.14): an opponent within the winner's range loses -/
theorem win_in_loses (M : MP) (n pl q : Nat) (g : Game) (p : SB.Pl) (hp : g.pls[q]? = some p)
    (hne : q ≠ pl) (ht : M.team q ≠ M.team pl) (hr : inR M n g pl q = true) :
    ((winR M n pl).run g).pls[q]? = some { p with lost := true } := by
  apply lose_lost _ _ _ _ _ hp; have hl : q < g.pls.length := (List.getElem?_eq_some_iff.mp hp).1
  simp [winWho, hl, hne, ht, hr]

/-- THEOREM (801.14): a player outside the winner's range (or the winner, or a teammate) is untouched -/
theorem win_out_stays (M : MP) (n pl q : Nat) (g : Game)
    (h : q = pl ∨ M.team q = M.team pl ∨ inR M n g pl q = false) :
    ((winR M n pl).run g).pls[q]? = g.pls[q]? := by
  apply lose_other; simp only [winWho, List.mem_filter, not_and, Bool.and_eq_true, bne_iff_ne, ne_eq]
  intro _; rcases h with h | h | h <;> simp [h]

/-- 104.4h / 809.5c: the emperor's draw also applies to each member of
that emperor's team. -/
def drawIncludes (g : Game) (direct : Nat → Bool) (seat : Nat) : Bool :=
  direct seat || (empG g && g.emp.any (fun emperor => direct (emperor (teamOf g seat))))

theorem drawIncludes_emperor (g : Game) (direct : Nat → Bool) (seat : Nat) (emperor : Nat → Nat)
    (he : empG g = true) (hm : g.emp = some emperor)
    (hd : direct (emperor (teamOf g seat)) = true) : drawIncludes g direct seat = true := by
  simp [drawIncludes, he, hm, hd]

/-- 801.15: the players for whom the game is a draw: the controller and everyone in its range -/
def drawWho (M : MP) (n pl : Nat) (g : Game) : List Nat :=
  (List.range g.pls.length).filter (drawIncludes g (fun q => q == pl || inR M n g pl q))
def drawR (M : MP) (n pl : Nat) : EffI := .seq (scopedDrawE (drawWho M n pl)) (.lose (drawWho M n pl))

/-- THEOREM (801.15): the controller and every player in its range leave the game (the draw is
recorded), every player outside it is untouched and keeps playing -/
theorem drawR_spec (M : MP) (n pl q : Nat) (g : Game) :
    isDraw ((drawR M n pl).run g) = true ∧
    (∀ p, g.pls[q]? = some p → (q = pl ∨ inR M n g pl q = true) →
      ((drawR M n pl).run g).pls[q]? = some { p with lost := true }) ∧
    (empG g = false → q ≠ pl → inR M n g pl q = false → ((drawR M n pl).run g).pls[q]? = g.pls[q]?) := by
  have hb : ((scopedDrawE (drawWho M n pl)).run g).pls = g.pls := scopedDraw_pls _ g
  refine ⟨?_, fun p hp hq => ?_, fun he hne hr => ?_⟩
  · simp only [drawR, EffI.run]
    simp only [isDraw, loseRun, scopedDrawE, EffI.run, Ext.put] at *; simp
  · show (EffI.lose _).run ((scopedDrawE (drawWho M n pl)).run g) |>.pls[q]? = _
    have hp' : ((scopedDrawE (drawWho M n pl)).run g).pls[q]? = some p := by rw [hb]; exact hp
    apply lose_lost _ _ _ _ _ hp'
    have hl : q < g.pls.length := (List.getElem?_eq_some_iff.mp hp).1
    have hi : inR M n ((scopedDrawE (drawWho M n pl)).run g) pl q = inR M n g pl q := by
      simp [inR, scopedDraw_combatRangeRing]
    simp only [drawWho, drawIncludes, List.mem_filter, List.mem_range, hb, Bool.or_eq_true, beq_iff_eq, hi]
    exact ⟨hl, .inl hq⟩
  · show (EffI.lose _).run ((scopedDrawE (drawWho M n pl)).run g) |>.pls[q]? = _
    rw [lose_other, hb]
    have he' : empG ((scopedDrawE (drawWho M n pl)).run g) = false := he
    simp only [drawWho, drawIncludes, he', Bool.false_and, Bool.or_false, List.mem_filter, Bool.or_eq_true, beq_iff_eq, not_and]
    intro _ h; rcases h with h | h
    · exact hne h
    · have : inR M n ((scopedDrawE (drawWho M n pl)).run g) pl q = inR M n g pl q := by
        simp [inR, scopedDraw_combatRangeRing]
      rw [this, hr] at h; cases h

/-- When a range-limited draw reaches an emperor, each member of that
emperor's team is included in the departure. -/
theorem drawR_emperor_team (M : MP) (n pl q : Nat) (g : Game) (p : SB.Pl)
    (he : empG g = true) (emperor : Nat → Nat) (hm : g.emp = some emperor)
    (hq : g.pls[q]? = some p)
    (hd : emperor (teamOf g q) = pl ∨ inR M n g pl (emperor (teamOf g q)) = true) :
    ((drawR M n pl).run g).pls[q]? = some { p with lost := true } := by
  let recorded := (scopedDrawE (drawWho M n pl)).run g
  change ((EffI.lose (drawWho M n pl)).run recorded).pls[q]? = _
  have hp : recorded.pls[q]? = some p := hq
  apply lose_lost _ _ _ _ _ hp
  have range : inR M n recorded pl (emperor (teamOf g q)) =
      inR M n g pl (emperor (teamOf g q)) := by
    simp [recorded, inR, scopedDraw_combatRangeRing]
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).1, ?_⟩
  apply drawIncludes_emperor recorded _ q emperor he hm
  change ((emperor (teamOf g q) == pl) || inR M n recorded pl (emperor (teamOf g q))) = true
  simpa [range] using hd

end CR.CovB2_Range

namespace CR.CovB2_Range
open CR CR.Gm CR.GameValid CR.MultiR102 CR.EffWinLose CR.GameValidStack

/-- 801.16/104.4f: a mandatory loop: the game is a draw for each player controlling an object in the
loop (`inLoop`) and for each player within the range of influence of any of them -/
def loopWho (M : MP) (n : Nat) (inLoop : Nat → Bool) (g : Game) : List Nat :=
  (List.range g.pls.length).filter (drawIncludes g (fun q =>
    inLoop q || (List.range g.pls.length).any fun l => inLoop l && inR M n g l q))
def loopR (M : MP) (n : Nat) (inLoop : Nat → Bool) : EffI := .seq (scopedDrawE (loopWho M n inLoop)) (.lose (loopWho M n inLoop))

theorem scopedDraw_liveP (who : Game → List Nat) (g : Game) :
    liveP ((scopedDrawE who).run g) = liveP g := by
  funext k
  simp only [liveP, scopedDraw_pls]

theorem loopR_spec (M : MP) (n : Nat) (inLoop : Nat → Bool) (q : Nat) (g : Game) :
    isDraw ((loopR M n inLoop).run g) = true ∧
    (∀ p, g.pls[q]? = some p → (inLoop q = true ∨ ∃ l < g.pls.length, inLoop l = true ∧ inR M n g l q = true) →
      ((loopR M n inLoop).run g).pls[q]? = some { p with lost := true }) ∧
    (empG g = false → inLoop q = false → (∀ l, inLoop l = true → inR M n g l q = false) →
      ((loopR M n inLoop).run g).pls[q]? = g.pls[q]?) := by
  have hb : ((scopedDrawE (loopWho M n inLoop)).run g).pls = g.pls := scopedDraw_pls _ g
  have hi : ∀ l, inR M n ((scopedDrawE (loopWho M n inLoop)).run g) l q = inR M n g l q := fun l => by
    simp [inR, scopedDraw_combatRangeRing]
  refine ⟨?_, fun p hp hq => ?_, fun he h1 h2 => ?_⟩
  · simp only [loopR, EffI.run]; simp only [isDraw, loseRun, scopedDrawE, EffI.run, Ext.put] at *; simp
  · show (EffI.lose _).run ((scopedDrawE (loopWho M n inLoop)).run g) |>.pls[q]? = _
    have hp' : ((scopedDrawE (loopWho M n inLoop)).run g).pls[q]? = some p := by rw [hb]; exact hp
    apply lose_lost _ _ _ _ _ hp'
    have hl : q < g.pls.length := (List.getElem?_eq_some_iff.mp hp).1
    simp only [loopWho, drawIncludes, List.mem_filter, List.mem_range, hb, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, hi]
    refine ⟨hl, .inl ?_⟩
    rcases hq with h | ⟨l, hl', h1, h2⟩
    · exact .inl h
    · exact .inr ⟨l, hl', h1, h2⟩
  · show (EffI.lose _).run ((scopedDrawE (loopWho M n inLoop)).run g) |>.pls[q]? = _
    rw [lose_other, hb]
    have he' : empG ((scopedDrawE (loopWho M n inLoop)).run g) = false := he
    simp only [loopWho, drawIncludes, he', Bool.false_and, Bool.or_false, List.mem_filter,
      Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, hi, not_and]
    intro _ h; rcases h with h | ⟨l, _, h3, h4⟩
    · rw [h1] at h; cases h
    · rw [h2 l h3] at h4; cases h4

end CR.CovB2_Range
