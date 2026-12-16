import CR.SettledBoard
import CR.FaceStep
import CR.AbilityCopy
/-!
# W1 K16: 704.5v (Siege at defense 0) on the settled board

Re-credit (W1): the ledger credited 704.5v to BattleSBA.nonsiege_zero_defense, whose content is the
non-Siege rule 704.5w. 704.5v is the Siege rule: when the state-based actions are done, no Siege with
defense 0 that is not the source of a triggered ability still waiting (Perm.chapterPending) is on the
battlefield. The pending-source exception is BattleSBA.siege_pending_stays. Quantified over every game.
-/
namespace CR.CovW1_K16
open CR CR.Gm CR.SettledBoard CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (704.5v): on a board where no state-based action applies, every Siege with defense 0 is the
source of an ability that has triggered but not yet left the stack -/
theorem siege_zero_gone (g : Game) (h : Gm.applies g = false) (o : SB.Perm) (ho : o ∈ (bfView g).bf)
    (hs : o.siege = true) (hc : o.chapterPending = false) : o.defense ≠ 0 := by
  intro hd
  have hx : SB.dies (bfView g) o = true := by simp [SB.dies, hd, hs, hc]
  rw [nodies g h o ho] at hx; cases hx

/-- Reads a transition to zero for this battle's defense counter kind.
An event for a battle that already had no defense cannot match. -/
def lastDefenseRemoved (battle : Nat) : Event → Bool
  | .ext tag [id, kind, before, after] =>
    tag == counterPlacementEventTag && id == (battle : Int) &&
      kind == SpecialCounterKind.defense.key && decide (0 < before) && after == 0
  | _ => false

theorem lastDefenseRemoved_matches (battle before : Nat) (positive : 0 < before) :
    lastDefenseRemoved battle (.ext counterPlacementEventTag
      [battle, SpecialCounterKind.defense.key, before, 0]) = true := by
  simp [lastDefenseRemoved, positive]

theorem lethal_defense_damage_logs_removal (g : Game) (source battle damage : Nat) (o : GO)
    (found : g.objs.find? (fun x => x.p.id == battle && onBf x) = some o)
    (siege : o.p.siege = true) (defended : 0 < o.p.defense) (lethal : o.p.defense ≤ damage)
    (available : dmgAt g battle = true) (unshielded : shieldedAt g battle = false) :
    (((prim source g (.dmg battle damage)).evs.drop g.evs.length).any
      (lastDefenseRemoved battle)) = true := by
  have positive : damage ≠ 0 := by omega
  have event := battle_defense_removed_by_damage g battle damage o found
    (by simp [siege]) positive (by omega)
  rw [Nat.sub_eq_zero_of_le lethal] at event
  simp only [prim, positive, available, Bool.not_true, Bool.false_eq_true, or_false, ite_false,
    unshielded, List.drop_left]
  exact List.any_eq_true.mpr ⟨_, List.mem_cons_of_mem _ event,
    lastDefenseRemoved_matches battle o.p.defense defended⟩

def defenseCounterSubject (target : Nat) (o : GO) : Bool :=
  onBf o && o.p.id == target && (o.p.siege || o.p.battleNS)

private def removeDefenseFrom (target amount : Nat) (o : GO) : GO :=
  if defenseCounterSubject target o then { o with p := { o.p with defense := o.p.defense - amount } }
  else o

/-- Remove defense counters directly, without dealing damage. The count event
uses the same before-and-after encoding as counters lost to damage. -/
def removeDefenseCounters (target amount : Nat) : EffI :=
  .gen (fun _ => removeDefenseFrom target amount)
    (fun g =>
      match g.objs.find? (defenseCounterSubject target) with
      | none => g
      | some o =>
        let before := o.p.defense
        if amount == 0 || before == 0 then g
        else { g with evs := g.evs ++ [.ext counterPlacementEventTag
          [target, SpecialCounterKind.defense.key, before, Int.ofNat (before - amount)]] })
    (fun _ o => by
      unfold removeDefenseFrom
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (fun g => by
      dsimp only
      split
      · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem removeDefenseCounters_last (target amount : Nat) (g : Game) (o : GO)
    (found : g.objs.find? (defenseCounterSubject target) = some o)
    (defended : 0 < o.p.defense) (enough : o.p.defense ≤ amount) :
    (((removeDefenseCounters target amount).run g).evs.drop g.evs.length).any
      (lastDefenseRemoved target) = true := by
  have positive : amount ≠ 0 := by omega
  have before : o.p.defense ≠ 0 := by omega
  simp [removeDefenseCounters, EffI.run, genRun, found, positive, before,
    Nat.sub_eq_zero_of_le enough, lastDefenseRemoved_matches target o.p.defense defended]

/-- 310.12b: after the Siege's triggered ability resolves, only
the resulting exiled object can receive the free transformed cast. -/
def siegeDefeat (battle controller : Nat) : EffI :=
  .bind (.leave battle .exile) (offerFreeTransformed controller)

/-- The normal collector supplies a live instance to a Siege through
its subtype, independently of the card's printed keyword list. -/
def siegeDefeatRow : KT where
  flag := siegeDefeatFlag
  pat := fun _ o _ event =>
    if o.p.siege && lastDefenseRemoved o.p.id event then some o.p.id else none

def configureSiegeDefeat (rules : Rules) (g : Game) : Option (Rules × Game) :=
  let installed := g.kwT.findIdx? (fun row => row.flag == siegeDefeatFlag)
  let index := installed.getD g.kwT.length
  let effect := fun key =>
    if isKT key && !isGT key && ktJ key == index then siegeDefeat key.1 (ktC key)
    else rules.eff key
  if index < 64 ∧ rules.table.n ≤ 64 then
    let rows := if installed.isSome then g.kwT else g.kwT ++ [siegeDefeatRow]
    some ({ rules with eff := effect }, { g with kwT := rows })
  else none

theorem siegeDefeatRow_matches (parameter before : Nat) (g : Game) (o : GO)
    (siege : o.p.siege = true) (positive : 0 < before) :
    siegeDefeatRow.pat g.view o parameter (.ext counterPlacementEventTag
      [o.p.id, SpecialCounterKind.defense.key, before, 0]) = some o.p.id := by
  simp [siegeDefeatRow, siege, lastDefenseRemoved_matches _ _ positive]

theorem siegeDefeatRow_ignores_other_events (parameter : Nat) (g : Game) (o : GO)
    (event : Event) (other : lastDefenseRemoved o.p.id event = false) :
    siegeDefeatRow.pat g.view o parameter event = none := by
  simp [siegeDefeatRow, other]

theorem siegeDefeat_intrinsic (g : Game) (o : GO) (battlefield : onBf o = true)
    (siege : o.p.siege = true) (abilities : (UNow.uNow g.tbase g o o.p.id).abP.isSome = true) :
    (siegeDefeatFlag, 0) ∈ ktInstances g o siegeDefeatRow := by
  by_cases marked : (siegeDefeatFlag, 0) ∈ kwP6 g o
  · exact ktInstances_contains g o siegeDefeatRow _ marked
  · simp [ktInstances, siegeDefeatRow, battlefield, siege, abilities, marked]

theorem siegeDefeat_lost_abilities (g : Game) (o : GO)
    (lost : (UNow.uNow g.tbase g o o.p.id).abP = none) :
    ktInstances g o siegeDefeatRow = kwP6 g o := by
  simp [ktInstances, lost]

private def siegeDefeatGame : Game :=
  let front : SB.Perm :=
    { id := 0, ctrl := 0, name := 10, tough := 0, damage := 0, dt := false,
      legend := false, creatureOrBattle := true, siege := true, defense := 4, ctype := 2 ^ SB.CT.battle }
  let back : SB.Perm :=
    { front with
      name := 11, siege := false, creatureOrBattle := true, power := 2, tough := 3,
      ctype := 2 ^ SB.CT.creature }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .battlefield, p := front, nrm := some front, alt := [back], lay := Lay.tdfc }]
    pls := [player, player], fresh := 1 }

#guard
  let addShield (o : GO) : GO := { o with p := { o.p with ctrs := [SB.CK.shield] } }
  let shielded := { siegeDefeatGame with objs := siegeDefeatGame.objs.map addShield }
  let first := prim 3 shielded (.dmg 0 5)
  let after := runPrims 3 first [.dmg 0 2, .dmg 0 2, .dmg 0 1]
  first.evs.isEmpty && (after.evs.filter (lastDefenseRemoved 0)).length == 1

#guard
  let first := (removeDefenseCounters 0 1).run siegeDefeatGame
  let after := (removeDefenseCounters 0 5).run first
  let repeated := (removeDefenseCounters 0 1).run after
  (objById first 0).any (fun o => o.p.defense == 3) &&
    (objById after 0).any (fun o => o.p.defense == 0 && o.p.damage == 0) &&
    (repeated.evs.filter (lastDefenseRemoved 0)).length == 1

theorem siege_defeat_offers_exiled_back_face :
    let game := (siegeDefeat 0 0).run siegeDefeatGame
    (objById game 1).any (fun o => o.zone == .exile && o.p.name == 10) = true ∧
      freeTransformedFor game 0 1 = true := by
  decide

private def siegeDefeatRules : Rules :=
  { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
    cost := fun _ => ⟨{}, 3, 0, {}⟩, sorc := fun _ => true,
    ab := fun _ => [], mab := fun _ => [], main := true }

#guard
  (configureSiegeDefeat siegeDefeatRules siegeDefeatGame).any fun (rules, ready) =>
    let partialLoss := (removeDefenseCounters 0 1).run ready
    let defeated := (removeDefenseCounters 0 3).run partialLoss
    let damageDefeat := prim 3 ready (.dmg 0 4)
    let gained (pre post : Game) :=
      collect rules.abil pre post (post.evs.drop pre.evs.length)
    let waiting := gained partialLoss defeated
    let marked := { ready with objs := ready.objs.map fun o =>
      { o with p := { o.p with kwp := [(siegeDefeatFlag, 0)] }
               nrm := o.nrm.map fun printed => { printed with kwp := [(siegeDefeatFlag, 0)] } } }
    let stripped := { ready with ext := fun tag =>
      if tag = lsTag then [[0, abRk, 1, 0, 1, 0, 0]] else ready.ext tag }
    let resolve (w : Waiting (Nat × Nat)) := (rules.eff w.ab).run defeated
    (gained ready partialLoss).isEmpty && waiting.length == 1 &&
      (gained ready damageDefeat).map (·.ab) == waiting.map (·.ab) &&
      (gained marked (prim 3 marked (.dmg 0 4))).length == 1 &&
      (gained stripped (prim 3 stripped (.dmg 0 4))).isEmpty &&
      waiting.any fun w =>
        w.ctrl == 0 && (objById (resolve w) 0).isNone &&
          freeTransformedFor (resolve w) 0 1

#guard
  (configureSiegeDefeat siegeDefeatRules siegeDefeatGame).any fun (rules, ready) =>
    let defeated := (removeDefenseCounters 0 4).run ready
    let incoming (g : Game) : CC :=
      { c := { ps := { s := { g := g }, active := 0, passes := 0, holder := 0 }, pools := [{}, {}] } }
    let onStack := (fcRound rules (fun _ => none) (fun _ => none) (fun _ => .battlefield)
      (fun _ => []) (fun _ _ => true) {} 0 (incoming ready) (incoming defeated)).c.ps.s
    let check (s : WG) :=
      ((TMove.check 2 0).apply rules { (incoming s.g).c with ps := { (incoming s.g).c.ps with s } }).ps.s
    let stillOnStack := check onStack
    let afterLeaving := check { stillOnStack with stack := [] }
    let resolved := resolveTop rules.abil
      (fun key state => { state with g := (rules.eff key).run state.g }) 2 0 onStack
    let activatedOnly := check { g := defeated, stack := [(0, 1)] }
    let sourceless := check { g := defeated, stack := [(0, gtKey 0 0 0)] }
    (findBf onStack.g 0).isSome && onStack.stack.length == 1 &&
      (findBf stillOnStack.g 0).isSome &&
      (findBf afterLeaving.g 0).isNone && freeTransformedFor resolved.g 0 1 &&
      (findBf activatedOnly.g 0).isNone && (findBf sourceless.g 0).isNone

#guard
  (configureSiegeDefeat siegeDefeatRules siegeDefeatGame).any fun (rules, ready) =>
    (configureSiegeDefeat rules ready).any fun (reconfigured, board) =>
      let defeated := prim 3 board (.dmg 0 4)
      let waiting := collect reconfigured.abil board defeated defeated.evs
      board.kwT.length == ready.kwT.length && waiting.length == 1

#guard
  (configureSiegeDefeat siegeDefeatRules siegeDefeatGame).any fun (rules, board) =>
    let defeated := prim 3 board (.dmg 0 4)
    let waiting := collect rules.abil board defeated defeated.evs
    waiting.any fun w =>
      let original : WG := { g := defeated, stack := [w.ab], etg := [(0, w.ab, [])], efresh := 1 }
      let copied := CR.AbilityCopy.copyEntry original 0 0
      let check (state : WG) :=
        ((TMove.check 2 0).apply rules
          { ps := { s := state, active := 0, passes := 0, holder := 0 }, pools := [{}, {}] }).ps.s
      let onlyCopy := check (eraseU copied 0)
      let onlyOriginal := check (eraseU copied 1)
      let copyResolved := check { copied with stack := copied.stack.drop 1 }
      copied.stack.length == 2 && onlyCopy.stack == [w.ab] &&
        (findBf onlyCopy.g 0).isNone && (findBf onlyOriginal.g 0).isSome &&
        (findBf copyResolved.g 0).isSome

private def siegeDefeatCast : FC :=
  let game := (siegeDefeat 0 0).run siegeDefeatGame
  let priority : PS := { s := { g := game }, active := 0, holder := 0, passes := 0 }
  let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [{}, {}] } } }
  fcstepF siegeDefeatRules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false start (.castC 1 0 0 [])

#guard
  let g := siegeDefeatCast.cc.c.ps.s.g
  (objById g 2).any (fun o => o.zone == .stack && o.p.name == 11) &&
    EnterTF.marked g 2 && !freeTransformedFor g 0 1

#guard
  let advance (s : FC) := fcstepF siegeDefeatRules (fun _ => none) (fun _ => none)
    (fun _ => .battlefield) (fun _ => []) (fun _ _ => true) {} false s (.m .pass)
  let g := (advance (advance siegeDefeatCast)).cc.c.ps.s.g
  (objById g 3).any (fun o => o.zone == .battlefield && o.p.name == 11) &&
    g.tback.contains (3, 1)

/-- Keeping the source alive for the trigger window adds no events.
The later collector still sees exactly those produced by the resolving effect. -/
theorem resolutionProtection_preserves_events (s : WG) (effect : EffI) (g : Game) :
    ((protectSiegeDefeat s effect).run g).evs = (effect.run g).evs := by
  simp [protectSiegeDefeat, EffI.run, genRun]

#guard
  let damageKey : Nat × Nat := (3, 0)
  let effect (key : Nat × Nat) : EffI :=
    if key = damageKey then EffI.prims 3 [Prim.dmg 0 4] else siegeDefeatRules.eff key
  let damageRules := { siegeDefeatRules with eff := effect }
  (configureSiegeDefeat damageRules siegeDefeatGame).any fun (rules, board) =>
    let spell : SB.Perm :=
      { id := damageKey.1, ctrl := 0, name := 12, tough := 0, damage := 0, dt := false,
        legend := false, creatureOrBattle := false, ctype := 2 ^ SB.CT.instant }
    let casting := { board with objs := board.objs ++ [{ zone := .stack, p := spell }], fresh := 4 }
    let priority : PS :=
      { s := { g := casting, stack := [damageKey] }, active := 0, holder := 1, passes := 1 }
    let start : FC :=
      { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [{}, {}] } } }
    let pass (state : FC) := fcstepF rules (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false state (.m .pass)
    let waiting := pass start
    let window := waiting.cc.c.ps.s
    let resolved := (pass (pass waiting)).cc.c.ps.s.g
    let countered := window.etg.any fun record =>
      let erased := eraseU window record.1
      let c := waiting.cc.c
      let checked := ((TMove.check 2 0).apply rules { c with ps := { c.ps with s := erased } }).ps.s
      record.2.1.1 == 0 && erased.stack.isEmpty && (findBf checked.g 0).isNone &&
        (objById checked.g erased.g.fresh).any (fun o => o.zone == .graveyard && o.p.name == 10)
    (findBf window.g 0).any (fun o => o.p.defense == 0) &&
      window.stack.length == 1 && window.stack.all (fun key => key.1 == 0 && isKT key) &&
      countered && resolved.objs.any (fun o => o.zone == .exile && o.p.name == 10 &&
        freeTransformedFor resolved 0 o.p.id)

#guard
  (configureSiegeDefeat siegeDefeatRules siegeDefeatGame).any fun (rules, board) =>
    let before : WG := { g := board, stack := [(3, 2)] }
    let priority : PS := { s := before, active := 0, holder := 1, passes := 1 }
    let after := (gpass rules.table rules.abil
      (fun _ state => { state with g := prim 3 state.g (.dmg 0 4) }) priority).s
    let defeating := resolveTop rules.abil
      (fun key state => { state with g := (rules.eff key).run state.g }) 2 0 after
    (findBf after.g 0).any (fun o => o.p.defense == 0) &&
      after.stack.length == 1 && after.stack.all (fun key => key.1 == 0 && isKT key) &&
      freeTransformedFor defeating.g 0 1

#guard
  let matching : Event := .lifeChg 0 1
  let watched : DT :=
    { ctrl := 0, src := 0, k := 1, dur := .once, born := 0
      ref := some (0, .battlefield), pat := fun event => event == matching }
  let original : WG :=
    { g := siegeDefeatGame, stack := [(3, 2)], dels := [watched], dfresh := 1 }
  let first := resolveTop (fun _ => []) (fun _ state =>
    { state with g := { state.g with
      evs := state.g.evs ++ [matching], dnew := [{ watched with k := 2, born := 1 }] } }) 2 0 original
  let second := resolveTop (fun _ => []) (fun _ state =>
    { state with g := { state.g with evs := state.g.evs ++ [matching] } }) 2 0 first
  first.stack == [(0, 4)] && first.dels.map (·.uid) == [1] &&
    first.g.dnew.isEmpty && first.g.drefs.contains ((0, 4), 0, .battlefield) &&
    second.stack == [(0, 6)] && second.dels.isEmpty

end CR.CovW1_K16
