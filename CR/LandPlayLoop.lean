import CR.FaceStep
/-!
# 305.2b, 305.3, 305.4 on the loop's land input (R34)

The loop plays a land through `FIn.land i` (fcstep): accepted only when mayLandF holds (main phase,
the active player or team holds priority with an empty stack, the actor has a land play
left, and the card is a land in their hand). Otherwise the input is ignored (305.2b, 305.3:
"ignore any part of an effect that instructs a player to do so" = no change at all).

* 305.2b: at or over the number of lands the player can play, the land input changes nothing
* 305.3: a land is played only by an active player, from their own hand
* 305.4: lands put onto the battlefield by spells and abilities (the board operation putOnto behind
  EffI.putOnto) are not lands played: the count of lands played (Game.tlands) is unchanged
* 305.2: an accepted land play counts exactly one land played
-/
namespace CR.LandPlayLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-- THEOREM (305.2b): with as many lands played this turn as allowed, the land input changes nothing -/
theorem no_more_lands (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : landsAllowed R s.cc.c.ps.s.g (landActor R s i) ≤ landUses s.cc.c.ps.s.g (landActor R s i)) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have hm : mayLandF R s i = false := by
    simp only [mayLandF, Bool.and_eq_false_iff]; left; right
    exact decide_eq_false (by omega)
  simp [fcstep, hd, hm]

/-- THEOREM (305.3): unless the active player or team holds priority, the land input changes nothing -/
theorem only_active (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (hh : activeLandPriority s = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  have hm : mayLandF R s i = false := by
    simp only [mayLandF, Bool.and_eq_false_iff]; left; left; left; right; simpa using hh
  simp [fcstep, hd, hm]

/-- THEOREM (305.3): an accepted land play takes a land card from a permitted zone -/
theorem from_allowed_zone (s : FC) (i : Nat) (h : mayLandF R s i = true) :
    ∃ o, findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i = some o ∧ R.isLand o.p.name = true := by
  simp only [mayLandF, Bool.and_eq_true] at h
  revert h; cases findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i with
  | none => simp
  | some o => intro h; exact ⟨o, rfl, by simpa using h.2⟩

/-- THEOREM (305.2): an accepted land play counts exactly one more land played this turn: the step
is the land move landC followed by the SBA/trigger check, and landC adds exactly one to the turn's
aggregate count (`Game.tlands`) -/
theorem counts_one (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (h : mayLandF R s i = true)
    (hmv : ReplGame.moveOK s.cc.c.ps.s.g i (landOrigin R s i) .battlefield = true) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) =
      { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                       (landReady R s.cc (landActor R s i) i) } ∧
    (landC R s.cc.c (landActor R s i) i).ps.s.g.tlands = s.cc.c.ps.s.g.tlands + 1 := by
  refine ⟨by simp [fcstep, hd, h, hmv], ?_⟩
  obtain ⟨o, hf, hl⟩ := from_allowed_zone R s i h
  simp only [landC, hf, hl, ite_true]; split <;> rfl

/-- The land input can name a teammate's card but never an opposing player's card. -/
theorem landActor_on_team (s : FC) (i : Nat) :
    teamOf s.cc.c.ps.s.g (landActor R s i) = teamOf s.cc.c.ps.s.g s.pos.active := by
  unfold landActor
  dsimp only
  split
  · rfl
  · cases h : (drawStepSeats s.pos.active s.cc.c.ps.s.g).find? (fun seat =>
        (findPlayableLand R s.cc.c.ps.s.g seat i).isSome) with
    | none => rfl
    | some pl =>
      have hm := List.mem_of_find?_eq_some h
      unfold drawStepSeats at hm
      split at hm
      · have ht := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
        simpa using ht
      · have ht : pl = s.pos.active := by simpa using hm
        simp [ht]

/-- 805.4c: an accepted Giant land play consumes one play from its own seat only. -/
theorem counts_seat (s : FC) (i : Nat) (h : mayLandF R s i = true) :
    let pl := landActor R s i
    (landC R s.cc.c pl i).ps.s.g.landSeats = pl :: s.cc.c.ps.s.g.landSeats := by
  obtain ⟨o, hf, hl⟩ := from_allowed_zone R s i h
  simp only [landC, hf, hl, ite_true]
  split <;> rfl

/-- 702.187c: a costless mayhem permission extends the land play
zone for the card's owner, with the normal timing and land allowance. -/
theorem mayhem_land_allowed (s : FC) (i : Nat) (card : GO)
    (mode : s.pos.step = .main1 ∨ s.pos.step = .main2)
    (priority : activeLandPriority s = true) (empty : s.cc.c.ps.s.stack = [])
    (limit : landUses s.cc.c.ps.s.g (landActor R s i) < landsAllowed R s.cc.c.ps.s.g (landActor R s i))
    (hand : findHand s.cc.c.ps.s.g (landActor R s i) i = none)
    (noAdventure : adventureFor s.cc.c.ps.s.g (landActor R s i) i = false)
    (first : s.cc.c.ps.s.g.objs.find? (fun o =>
      o.p.id == i && o.zone == .graveyard && o.owner == landActor R s i &&
        R.mayhem (graveAbilityName o) == some none && wasDiscardedThisTurn s.cc.c.ps.s.g (landActor R s i) i) = some card)
    (land : R.isLand card.p.name = true) :
    mayLandF R s i = true ∧ landOrigin R s i = .graveyard := by
  have found : findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i = some card := by
    simpa [findPlayableLand, hand, noAdventure, Bool.and_assoc] using first
  have zone := List.find?_some first
  simp only [Bool.and_eq_true, beq_iff_eq] at zone
  obtain step | step := mode <;>
    simp [mayLandF, landOrigin, step, priority, empty, limit, found, land, zone.1.1.1.2]

#guard
  let rules (name : Nat) (offer : Option (Option Nat)) : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun n => ⟨{}, if n == 7 then 1 else 0, 0, {}⟩, sorc := fun _ => true, ab := fun _ => [], mab := fun _ => [],
      main := true, alts := fun n => if n == 7 then [⟨{}, 0, 0, {}⟩] else if n == 5 then [⟨{}, 1, 0, {}⟩] else [], isLand := (· == 6), mayhem := fun n => if n == name then offer else none }
  let front : SB.Perm :=
    { id := 1, ctrl := 0, name := 5, tough := 0, damage := 0, dt := false, legend := false,
      ctype := 1 <<< SB.CT.sorcery }
  let back : SB.Perm := { front with name := 6, ctype := 1 <<< SB.CT.land }
  let card : GO := { zone := .graveyard, p := front, nrm := some front, alt := [back], lay := Lay.mdfc }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let run (name : Nat) (offer : Option (Option Nat)) (discarded : Bool) (face spent : Nat) (spell : Bool) (alt : Option Nat) :=
    let card := if spell then { card with alt := [{ front with name := 7 }] } else card
    let g : Game :=
      { objs := [card], pls := [player, player], fresh := 2, tlands := spent,
        faceCh := fun _ => face,
        ext := fun tag => if tag == discardReceiptTag && discarded then [[0, 1]] else [] }
    let start : FC := { pos := ⟨1, 0, .main1⟩, cc := { c :=
      { ps := { s := { g := g }, active := 0, holder := 0, passes := 0 }, pools := [{ c := 1 }, {}] } } }
    let input := if spell then FIn.castC 1 0 0 [] alt else .land 1
    (fcstepF (rules name offer) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) {} false start input).cc.c
  let played := run 5 (some none) true 1 0 false none
  let casted := run 5 (some none) true 1 0 true none
  let alternate := run 5 (some none) true 1 0 true (some 0)
  let paid := run 5 (some (some 0)) true 1 0 true (some 1)
  paid.ps.s.stack == [(2, 0)] && (paid.pools.head?).any (·.c == 0) &&
    (run 5 (some (some 0)) true 1 0 true (some 0)).ps.s.g.fresh == 2 &&
    (run 5 (some (some 0)) false 1 0 true (some 1)).ps.s.g.fresh == 2 &&
  alternate.ps.s.stack == [(2, 0)] && (alternate.pools.head?).any (·.c == 1) &&
    casted.ps.s.stack == [(2, 0)] &&
    (objById casted.ps.s.g 2).any (fun o => o.zone == .stack && o.p.name == 7) &&
    (casted.pools.head?).any (·.c == 0) &&
    (run 7 (some none) true 1 0 true none).ps.s.g.fresh == 2 &&
    (run 7 (some (some 0)) true 1 0 true (some 0)).ps.s.g.fresh == 2 &&
    (run 5 (some none) false 1 0 true none).ps.s.g.fresh == 2 &&
    (objById played.ps.s.g 2).any (fun o => o.zone == .battlefield && o.p.name == 6) &&
    played.ps.s.g.tlands == 1 && played.ps.s.stack.isEmpty &&
    (run 6 (some none) true 1 0 false none).ps.s.g.fresh == 2 &&
    (run 5 (some (some 0)) true 1 0 false none).ps.s.g.fresh == 2 &&
    (run 5 (some none) false 1 0 false none).ps.s.g.fresh == 2 &&
    (run 5 (some none) true 0 0 false none).ps.s.g.fresh == 2 &&
    (run 5 (some none) true 1 1 false none).ps.s.g.fresh == 2

/-- 603.2 and 701.18a: the land-play event batch puts its matching
trigger into the waiting list before checking state-based actions. -/
theorem land_entry_triggers (R : Rules) (cc : CC) (player id : Nat)
    (w : Waiting (Nat × Nat))
    (matching : w ∈ collect R.abil cc.c.ps.s.g
      (phEnd (EnterTF.postMove (landC R cc.c player id).ps.s.g cc.c.ps.s.g.evs.length))
      (triggerEvents cc.c.ps.s.g
        (phEnd (EnterTF.postMove (landC R cc.c player id).ps.s.g cc.c.ps.s.g.evs.length))))
    (repeatable : R.tonce w.ab = false)
    (condition : (landC R cc.c player id).ps.s.wif w.ab
      (phEnd (EnterTF.postMove (landC R cc.c player id).ps.s.g cc.c.ps.s.g.evs.length)) = true) :
    w ∈ (landReady R cc player id).c.ps.s.pend := by
  have fired := trigNew_keeps R.abil R.tmore R.tonce _ _ _ w matching repeatable
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.mpr ⟨fired, condition⟩))

/-- 305.4 helpers: the board operations behind EffI.putOnto leave the count alone -/
theorem mvBf_tlands' (g : Game) (t : Nat) : (mvBf g t).tlands = g.tlands := by
  have h0 : (mvBf0 g t).tlands = g.tlands := by
    unfold mvBf0 moveFirst; split <;> rfl
  unfold mvBf; split
  · exact h0
  · exact h0

theorem attachG_tlands' (g : Game) (a t : Nat) : (attachG g a t).tlands = g.tlands := by
  rcases attachG_cases g a t with e | e <;> rw [e]; rfl

/-- THEOREM (305.4): putting a land onto the battlefield by an effect (the board operation
behind EffI.putOnto) is not playing a land: the count of lands played this turn does not move -/
theorem put_not_played (g : Game) (t h : Nat) : (putOnto g t h).tlands = g.tlands := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact mvBf_tlands' g t
  · rw [attachG_tlands']; exact mvBf_tlands' g t


/-- THEOREM (305.2): with no effect increasing it, a player can play exactly one land each turn -/
theorem one_land_default (g : Game) (pl : Nat) (h1 : R.extraP pl = 0) (h2 : ∀ nm, R.extraLands nm = 0) :
    landsAllowed R g pl = 1 := by
  simp only [landsAllowed, h1, h2]
  induction (g.objs.filter fun o => onBf o && o.p.ctrl == pl) with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- THEOREM (305.2): continuous effects may only increase the number of lands a player can play -/
theorem at_least_one (g : Game) (pl : Nat) : 1 ≤ landsAllowed R g pl := by
  unfold landsAllowed; omega

/-- A resolving instruction can direct a player to play a land from a
zone they can play it from. This uses the same turn allowance as the
ordinary special action and needs no priority check during resolution. -/
def landFromEffectAllowed (R : Rules) (g : Game) (player id : Nat) : Bool :=
  seatAllowed g g.apl player && decide (landUses g player < landsAllowed R g player) &&
    (findPlayableLand R g player id).any (fun card => R.isLand card.p.name)

private def countLandFrom (start player id : Nat) (g : Game) : Game :=
  if (g.evs.drop start).any (fun
      | .zone old _ _ _ => old == id
      | _ => false) then
    { g with tlands := g.tlands + 1, landSeats := player :: g.landSeats }
  else g

private theorem countLandFrom_book (start player id : Nat) : BookOnly (countLandFrom start player id) := by
  intro g
  unfold countLandFrom
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def playLandFromEffect (R : Rules) (player id : Nat) : EffI :=
  .look (fun g => if landFromEffectAllowed R g player id then g.evs.length + 1 else 0) fun
    | 0 => .prims 0 []
    | start + 1 => .seq (.move id .battlefield)
        (.book (countLandFrom start player id) (countLandFrom_book start player id))

/-- 400.7i: within the event batch of a permitted land play, find
the new battlefield object by the card identity used to play it. -/
def effectLandSuccessor (start id : Nat) (g : Game) : Option Nat :=
  ((g.evs.drop start).findSome? fun
    | .zone old entered _ .battlefield => if old == id then some entered else none
    | _ => none).filter fun entered => (findBf g entered).isSome

/-- Run the rest of a resolving instruction for the permanent created
by its land play. A denied play or a move redirected from the battlefield
supplies no permanent to its continuation. -/
def playLandFromEffectThen (R : Rules) (player id : Nat) (next : Nat → EffI) : EffI :=
  .look (fun g => g.evs.length) fun start =>
    .seq (playLandFromEffect R player id)
      (.look (fun g => ((effectLandSuccessor start id g).map Nat.succ).getD 0) fun
        | 0 => .prims 0 []
        | entered + 1 => next entered)

theorem playLandFromEffectThen_run (R : Rules) (g : Game) (player id : Nat) (next : Nat → EffI) :
    let played := (playLandFromEffect R player id).run g
    (playLandFromEffectThen R player id next).run g =
      match effectLandSuccessor g.evs.length id played with
      | none => played
      | some entered => (next entered).run played := by
  dsimp only
  simp only [playLandFromEffectThen, EffI.run]
  cases effectLandSuccessor g.evs.length id ((playLandFromEffect R player id).run g) <;> rfl

#guard
  let living : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let printed : SB.Perm :=
    { id := 1, name := 10, ctrl := 0, tough := 0, damage := 0,
      dt := false, legend := false, ctype := 2 ^ SB.CT.land }
  let land : GO := { zone := .hand, p := printed }
  let game : Game := { objs := [land], pls := [living], fresh := 3 }
  let rules : Rules :=
    { table := ⟨1, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => false, ab := fun _ => [], mab := fun _ => [],
      main := true, isLand := (· == 10) }
  let effect := playLandFromEffectThen rules 0 1 (fun id => .prims id [.life 0 (Int.ofNat id)])
  let entered := effect.run game
  let full := effect.run { game with tlands := 1, evs := [.zone 1 10 .hand .battlefield] }
  let redirect := { game with ext := fun tag => if tag == ReplGame.rTag then
    [[-1, 0, 6, 1, ReplGame.zc .hand, ReplGame.zc .battlefield, 2, ReplGame.zc .exile, 0, -1, 0]] else [] }
  let redirected := (ReplGame.replT effect).run redirect
  entered.tlands == 1 && (entered.pls.map (·.life) == [23]) &&
    (findBf entered 3).isSome && (full.pls.map (·.life) == [20]) &&
    (redirected.pls.map (·.life) == [20]) && (objById redirected 3).any (·.zone == .exile)

theorem effect_land_over_limit (R : Rules) (g : Game) (player id : Nat)
    (limit : landsAllowed R g player ≤ landUses g player) :
    (playLandFromEffect R player id).run g = g := by
  have denied : landFromEffectAllowed R g player id = false := by
    simp [landFromEffectAllowed, Nat.not_lt.mpr limit]
  simp [playLandFromEffect, EffI.run, denied, runPrims]

theorem effect_land_on_own_turn (R : Rules) (g : Game) (player id : Nat)
    (offTurn : seatAllowed g g.apl player = false) :
    (playLandFromEffect R player id).run g = g := by
  simp [playLandFromEffect, EffI.run, landFromEffectAllowed, offTurn, runPrims]

theorem effect_land_counts (R : Rules) (g : Game) (player id new : Nat) (fromZone toZone : Zone)
    (allowed : landFromEffectAllowed R g player id = true)
    (moved : .zone id new fromZone toZone ∈ ((EffI.move id .battlefield).run g).evs.drop g.evs.length) :
    ((playLandFromEffect R player id).run g).tlands = ((EffI.move id .battlefield).run g).tlands + 1 ∧
    ((playLandFromEffect R player id).run g).landSeats = player :: ((EffI.move id .battlefield).run g).landSeats := by
  simp only [playLandFromEffect, EffI.run, allowed, if_true]
  change (countLandFrom g.evs.length player id ((EffI.move id .battlefield).run g)).tlands = _ ∧
    (countLandFrom g.evs.length player id ((EffI.move id .battlefield).run g)).landSeats = _
  unfold countLandFrom
  rw [if_pos (List.any_eq_true.mpr ⟨_, moved, by simp⟩)]
  exact ⟨rfl, rfl⟩

end CR.LandPlayLoop
