import CR.GameMain
import CR.Range
import CR.Choice
/-!
# R102 (bundle B2): multiplayer options as a gate over the whole-game loop

The options in force (decided before play, 807.2/809.3) are data `MP`:
* `rng p`   : player p's range of influence (801.2; none = unlimited, the option is off);
* `team p`  : p's team (805, 809, 810; `id` = free-for-all);
* `adjOnly` : 809.3c: attacks only on a player seated immediately next to the attacker.
Configured ranges count distance in the seating order taken at turn start. Every input of
the multiplayer loop passes `mgate` first; a refused input changes nothing
(the player must choose again), an accepted one is an ordinary `lstep`.

THEOREMS (all over the real loop `lstep`/`lrun`):
* `mrun_lrun`, `mgated_ok`      801.1: the option is a filter on inputs; every invariant holds
* `atk_out_of_range`            801.3: attacking a player outside the range is refused
* `atk_teammate`, `atk_self`    801.3/805.10a/810.7: only opponents (other team) can be attacked
* `no_opp_no_attack`            801.3: no opponent in range -> no attack can be declared
* `atk_pw_out`, `atk_battle_out` 801.2d/801.3: planeswalker by controller, battle by protector
* `tgt_pl_out`, `tgt_obj_out`   801.4/801.2/801.5a: targets outside the range are refused
* `act_out`, `mana_out`         801.6: abilities of objects outside the range can't be activated
* `adj_only`                    809.3c: Emperor attacks only next seats
* `emp_reach2`, `gen_no_reach2` 809.3a: emperor range 2, general range 1
* `self_ok`, `off_ok`           801.2b/801.1: own seat always targetable; option off = old loop
-/
namespace CR.MultiR102
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

structure MP where
  rng : Nat → Option Nat := fun _ => none
  team : Nat → Nat := id
  adjOnly : Bool := false

def gOf (s : FC) : Game := s.cc.c.ps.s.g

/-- 801.2/800.4: seats of the players still in the game, in seating order -/
def ring (n : Nat) (g : Game) : List Nat := (List.range n).filter (liveP g)

def inR (M : MP) (n : Nat) (g : Game) (a b : Nat) : Bool :=
  match M.rng a with
  | none => true
  | some r => inRange (combatRangeRing n g) r a b

/-- Live players to the left of this seat, in turn order, wrapping around. -/
def liveSeatsToLeft (n : Nat) (g : Game) (player : Nat) : List Nat :=
  (ring n g).filter (· > player) ++ (ring n g).filter (· < player)

def eligibleInRangeChoosers (M : MP) (n : Nat) (g : Game) (controller : Nat)
    (appropriate : Nat → Bool) : List Nat :=
  (ring n g).filter fun player => appropriate player && inR M n g controller player

/-- 801.5c: if nobody appropriate is in range, the first appropriate
player to the left makes the choice. -/
def effectChooserOptions (M : MP) (n : Nat) (g : Game) (controller : Nat)
    (appropriate : Nat → Bool) : List Nat :=
  let nearby := eligibleInRangeChoosers M n g controller appropriate
  if nearby.isEmpty then ((liveSeatsToLeft n g controller).find? appropriate).toList else nearby

theorem effectChooserOptions_left_fallback (M : MP) (n : Nat) (g : Game) (controller : Nat)
    (appropriate : Nat → Bool) (nobody : eligibleInRangeChoosers M n g controller appropriate = []) :
    effectChooserOptions M n g controller appropriate =
      ((liveSeatsToLeft n g controller).find? appropriate).toList := by
  simp [effectChooserOptions, nobody]

theorem effectChooserOptions_local (M : MP) (n : Nat) (g : Game) (controller : Nat)
    (appropriate : Nat → Bool) (someone : eligibleInRangeChoosers M n g controller appropriate ≠ []) :
    effectChooserOptions M n g controller appropriate =
      eligibleInRangeChoosers M n g controller appropriate := by
  simp [effectChooserOptions, someone]

def withRangedEffectChooser (M : MP) (n controller key : Nat) (appropriate : Game → Nat → Bool)
    (effect : Nat → EffI) : EffI :=
  CR.Choice.withPlayerChoice controller key
    (fun g => effectChooserOptions M n g controller (appropriate g)) effect

theorem withRangedEffectChooser_fallback (M : MP) (n controller key : Nat) (g : Game)
    (appropriate : Game → Nat → Bool) (effect : Nat → EffI) (chooser : Nat)
    (nobody : eligibleInRangeChoosers M n g controller (appropriate g) = [])
    (closest : (liveSeatsToLeft n g controller).find? (appropriate g) = some chooser) :
    (withRangedEffectChooser M n controller key appropriate effect).run g = (effect chooser).run g := by
  unfold withRangedEffectChooser
  apply CR.Choice.withCombatPlayer_run
  rw [effectChooserOptions_left_fallback _ _ _ _ _ nobody, closest]
  by_cases nominated : g.picks (PlayerControl.choiceController g controller, key) = chooser <;>
    simp [CR.Choice.choosePlayerRef, nominated]

/-- 801.5b: the chooser's range does not change the index of a feasible effect option. -/
theorem ranged_chooser_keeps_option (M : MP) (n controller key chooser optionKey fallback count : Nat)
    (g : Game) (appropriate : Game → Nat → Bool) (feasible : Game → Nat → Bool)
    (option : Nat → EffI)
    (selected : CR.Choice.choosePlayerRef g controller key
      (effectChooserOptions M n g controller (appropriate g)) = some chooser)
    (index : g.picks (chooser, optionKey) < count)
    (possible : feasible g (g.picks (chooser, optionKey)) = true) :
    (withRangedEffectChooser M n controller key appropriate (fun player =>
      .choose player optionKey false fallback count feasible option)).run g =
      (option (g.picks (chooser, optionKey))).run g := by
  unfold withRangedEffectChooser
  rw [CR.Choice.withCombatPlayer_run g controller key chooser _ _ selected, CR.Choice.choose_run]
  rw [CR.Choice.pick_kept g chooser optionKey fallback count false feasible index (.inr possible)]

theorem selected_subject_in_range (g : Game) (protector : Game → Nat → Option Nat)
    (chooser key : Nat) (candidates : List Tgt) (allowed : Game → Tgt → Bool)
    (available : ∃ index, index < candidates.length ∧
      ReplGame.subjectChoiceFeasible protector chooser candidates allowed g index = true) :
    let index := pickC g chooser key false candidates.length candidates.length
      (ReplGame.subjectChoiceFeasible protector chooser candidates allowed)
    ∃ subject, candidates[index]? = some subject ∧
      ReplGame.subjectInRange g (protector g) chooser subject = true ∧ allowed g subject = true := by
  dsimp only
  have legal := (CR.Choice.pick_feasible g chooser key candidates.length candidates.length
    (ReplGame.subjectChoiceFeasible protector chooser candidates allowed) available).2
  let picked := pickC g chooser key false candidates.length candidates.length
    (ReplGame.subjectChoiceFeasible protector chooser candidates allowed)
  change ReplGame.subjectChoiceFeasible protector chooser candidates allowed g picked = true at legal
  cases subject : candidates[picked]? with
  | none => simp [ReplGame.subjectChoiceFeasible, subject] at legal
  | some value =>
    refine ⟨value, rfl, ?_⟩
    simpa [ReplGame.subjectChoiceFeasible, subject] using legal

theorem chooseRangedSubject_runs_allowed (g : Game) (protector : Game → Nat → Option Nat)
    (chooser key : Nat) (candidates : List Tgt) (allowed : Game → Tgt → Bool) (next : Tgt → EffI)
    (available : ∃ index, index < candidates.length ∧
      ReplGame.subjectChoiceFeasible protector chooser candidates allowed g index = true) :
    ∃ subject, ReplGame.subjectInRange g (protector g) chooser subject = true ∧
      allowed g subject = true ∧
      (ReplGame.chooseRangedSubject protector chooser key candidates allowed next).run g = (next subject).run g := by
  obtain ⟨subject, picked, inRange, legal⟩ :=
    selected_subject_in_range g protector chooser key candidates allowed available
  exact ⟨subject, inRange, legal, by simp only [ReplGame.chooseRangedSubject, EffI.run, picked]⟩

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game := { objs := [], pls := List.replicate 4 player, picks := fun _ => 3 }
  let options : MP := { rng := fun _ => some 0 }
  let effect := withRangedEffectChooser options 4 0 0 (fun _ seat => seat != 0)
    (fun seat => .prims seat [.life seat 2])
  (effect.run g).pls.map (·.life) == [20, 22, 20, 20]

def ctrlOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? (·.p.id == i)).map (·.p.ctrl)

/-- 801.2d: the controller-based range test, available with just the game state. -/
def objIn (M : MP) (n : Nat) (g : Game) (a i : Nat) : Bool :=
  match ctrlOf g i with
  | some c => inR M n g a c
  | none => false

def tgtIn (M : MP) (n : Nat) (g : Game) (a : Nat) : Tgt → Bool
  | .pl q => inR M n g a q
  | .obj i => objIn M n g a i

/-- 801.2d: a battlefield battle is also within range through its protector. -/
def battleProtectorInRange (M : MP) (n : Nat) (s : FC) (player battle : Nat) : Bool :=
  let g := gOf s
  (permOf g battle).any (·.hasType SB.CT.battle) &&
    (protNow g s.cc.prot battle).any (inR M n g player)

def objectInRange (M : MP) (n : Nat) (s : FC) (player id : Nat) : Bool :=
  objIn M n (gOf s) player id || battleProtectorInRange M n s player id

def targetInRange (M : MP) (n : Nat) (s : FC) (player : Nat) : Tgt → Bool
  | .pl opponent => tgtIn M n (gOf s) player (.pl opponent)
  | .obj id => objectInRange M n s player id

theorem battle_target_in_protector_range (M : MP) (n : Nat) (s : FC) (player battle : Nat)
    (reachable : battleProtectorInRange M n s player battle = true) :
    targetInRange M n s player (.obj battle) = true := by
  simp [targetInRange, objectInRange, reachable]

/-- 801.3, 805.10a, 809.3c: q is a player a may attack (or whose permanents a may attack) -/
def defOK (M : MP) (n : Nat) (g : Game) (a q : Nat) : Bool :=
  decide (q < n) && liveP g q && a != q && M.team a != M.team q && inR M n g a q &&
    (!M.adjOnly || dist (ring n g) a q == 1)

def atkIn (M : MP) (n : Nat) (s : FC) (player : Nat) (target : ATgt) : Bool :=
  (defOf (gOf s) s.cc.prot target).any (defOK M n (gOf s) player)

def attackIn (M : MP) (n : Nat) (s : FC) (entry : Nat × ATgt) : Bool :=
  atkIn M n s (declaringController (gOf s) s.pos.active entry.1) entry.2

/-- Range for a reselection uses the attacking creature's controller.
A battle is reachable through its current protector. -/
def reselectionInRange (M : MP) (n : Nat) (s : CC) (request : Nat × ATgt) : Bool :=
  let g := s.c.ps.s.g
  match permOf g request.1 with
  | none => false
  | some attacker =>
    match M.rng attacker.ctrl with
    | none => true
    | some _ =>
      match request.2 with
      | .pl player => inR M n g attacker.ctrl player
      | .pw walker => objIn M n g attacker.ctrl walker
      | .battle battle => (protNow g s.prot battle).any (inR M n g attacker.ctrl)

theorem reselection_battle_requires_reachable_protector (M : MP) (n : Nat) (s : CC)
    (id battle : Nat) (attacker : SB.Perm) (range : Nat)
    (source : permOf s.c.ps.s.g id = some attacker) (limited : M.rng attacker.ctrl = some range)
    (allowed : reselectionInRange M n s (id, .battle battle) = true) :
    ∃ protector, protNow s.c.ps.s.g s.prot battle = some protector ∧
      inR M n s.c.ps.s.g attacker.ctrl protector = true := by
  simp only [reselectionInRange, source, limited] at allowed
  simpa only [Option.any_eq_true] using allowed

def mgate (M : MP) (n : Nat) (s : FC) : FIn → Bool
  | .attack as => as.all (attackIn M n s)
  | .castC _ _ _ tg _ _ _ _ => tg.all (targetInRange M n s s.cc.c.ps.holder)
  | .m (.cast pl _) tg => (tg.getD []).all (targetInRange M n s pl)
  | .m (.act pl src _ _) tg => objectInRange M n s pl src && (tg.getD []).all (targetInRange M n s pl)
  | .m (.mana pl src _ _) _ => objectInRange M n s pl src
  | _ => true

/-- Publish the multiplayer range settings to the combat state once
before running a game. Subsequent checks read the live seating order. -/
def withMultiplayerCombatRanges (M : MP) (s : FC) : FC :=
  { s with cc.c.ps.s.g := withCombatRanges (gOf s) M.rng }

section run
variable (M : MP) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def mstep (s : FC) (i : FIn) : FC :=
  if mgate M R.table.n s i then lstep R ctr cpy dest tgt legal X a s i else s

def mrun (is : List FIn) (s : FC) : FC := is.foldl (mstep M R ctr cpy dest tgt legal X a) s

/-- Start an option-aware run with one source of range settings for
declarations and for reselections during resolution. -/
def mrunWithRanges (is : List FIn) (s : FC) : FC :=
  mrun M R ctr cpy dest tgt legal X a is (withMultiplayerCombatRanges M s)

def accepted : List FIn → FC → List FIn
  | [], _ => []
  | i :: is, s =>
    if mgate M R.table.n s i then i :: accepted is (lstep R ctr cpy dest tgt legal X a s i)
    else accepted is s

/-- 801.1: a run under the options is an ordinary run of the accepted inputs -/
theorem mrun_lrun : ∀ (is : List FIn) (s : FC),
    mrun M R ctr cpy dest tgt legal X a is s =
      lrun R ctr cpy dest tgt legal X a (accepted M R ctr cpy dest tgt legal X a is s) s
  | [], _ => rfl
  | i :: is, s => by
    simp only [mrun, List.foldl_cons, accepted, mstep]
    split
    · simp only [lrun, List.foldl_cons]; exact mrun_lrun is _
    · exact mrun_lrun is s

/-- a refused input leaves the game exactly as it was -/
theorem refused {s : FC} {i : FIn} (h : mgate M R.table.n s i = false) :
    mstep M R ctr cpy dest tgt legal X a s i = s := by simp [mstep, h]

theorem accepted_eq {s : FC} {i : FIn} (h : mgate M R.table.n s i = true) :
    mstep M R ctr cpy dest tgt legal X a s i = lstep R ctr cpy dest tgt legal X a s i := by
  simp [mstep, h]
end run

/-- 801.1: under any multiplayer options every whole-game invariant holds -/
theorem mgated_ok (M : MP) (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (is : List FIn) : GameOK R.table.n (mrun M R ctr cpy dest tgt legal X a is s) := by
  rw [mrun_lrun]; exact no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs _

theorem mrunWithRanges_ok (M : MP) (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC)
    (hs : Fresh R.table.n (withMultiplayerCombatRanges M s))
    (is : List FIn) : GameOK R.table.n (mrunWithRanges M R ctr cpy dest tgt legal X a is s) :=
  mgated_ok M R hR X hX ctr cpy dest tgt legal a (withMultiplayerCombatRanges M s) hs is

theorem all_false {α} {l : List α} {f : α → Bool} {x : α} (hx : x ∈ l) (h : f x = false) :
    l.all f = false := by
  cases hl : l.all f
  · rfl
  · rw [List.all_eq_true] at hl; rw [hl x hx] at h; exact absurd h (by simp)

theorem defOK_inR {M n g a q} (h : inR M n g a q = false) : defOK M n g a q = false := by
  simp [defOK, h]

/-- The declaration gate rejects an out-of-range player even when the
current reselection predicate accepts that same live opponent. -/
theorem player_reselection_range_gap (M : MP) (n : Nat) (s : FC) (attacker player : Nat)
    (attacking : attacker ∈ s.cc.atk)
    (opponent : opposingTeam (gOf s) s.cc.c.ps.active player = true)
    (live : liveP (gOf s) player = true) (seated : player < (gOf s).pls.length)
    (outside : inR M n (gOf s) (declaringController (gOf s) s.pos.active attacker) player = false)
    (unconfigured : (gOf s).ext combatRangeTag = [])
    (multipleDefenders : s.cc.chosenCombatDefender = none) :
    mgate M n s (.attack [(attacker, .pl player)]) = false ∧
      reatkOK s.cc (attacker, .pl player) = true := by
  constructor
  · simp [mgate, attackIn, atkIn, defOf, defOK_inR outside]
  · change s.cc.c.ps.s.g.ext combatRangeTag = [] at unconfigured
    simp only [combatRangeTag] at unconfigured
    simp [reatkOK, atkTgtOK, defOf, attacking, configuredReselectionInRange, combatTargetInRange, unconfigured,
      reselectionMatchesChosenDefender, multipleDefenders]
    dsimp [gOf] at opponent live seated
    exact ⟨⟨opponent, live⟩, seated⟩

/-- A seat recorded in the turn's range snapshot still cannot be
reselected as a player once it has left the game. -/
theorem departed_player_cannot_be_reselected (s : CC) (attacker player : Nat)
    (departed : liveP s.c.ps.s.g player = false) :
    reatkOK s (attacker, .pl player) = false := by
  simp [reatkOK, atkTgtOK, defOf, departed]

/-- On a four-seat table with range one, seat two is out of reach
from seat zero, but a pending reselection still redirects the attack there. -/
theorem four_seat_reselection_range_gap :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let creature : GO := {
      owner := 0, zone := .battlefield
      p := { id := 5, ctrl := 0, name := 5, power := 3, tough := 3, damage := 0
             dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }
    let g : Game := {
      objs := [creature], pls := List.replicate 4 player, fresh := 6
      reatk := [(5, .pl 3), (5, .pl 2)] }
    let combat : CC := {
      c := { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [{}, {}, {}, {}] }
      atk := [5], dfd := fun _ => .pl 1 }
    let s : FC := { pos := ⟨1, 0, .damage⟩, cc := combat }
    let options : MP := { rng := fun _ => some 1 }
    let configured := { combat with c.ps.s.g := withCombatRanges g options.rng }
    let departed := { configured with
      c.ps.s.g.pls := [player, { player with lost := true }, player, player] }
    let resumed := withMultiplayerCombatRanges options { s with cc := departed }
    let beforeTurn := fsOf resumed
    let nextTurn := withXqT [] 4 ⟨2, 2, .untap⟩ beforeTurn
    inR options 4 g 0 2 = false ∧
      mgate options 4 s (.attack [(5, .pl 2)]) = false ∧
      (absorbR true combat).dfd 5 = .pl 2 ∧
      reselectionInRange options 4 combat (5, .pl 2) = false ∧
      (absorbR true configured).dfd 5 = .pl 3 ∧ (absorbR true configured).joinedR = 2 ∧
      configuredReselectionInRange departed (5, .pl 1) = true ∧
      reatkOK departed (5, .pl 1) = false ∧ reatkOK departed (5, .pl 2) = false ∧
      reatkOK resumed.cc (5, .pl 2) = false ∧
      inR options 4 nextTurn.g 0 2 = true := by decide

/-- 801.2d/801.3/508.7e: seat zero can attack or redirect to a battle
protected by its neighbor even when the battle's controller sits farther away. -/
theorem battle_range_follows_protector :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let battle : GO := {
      owner := 2, zone := .battlefield
      p := { id := 9, ctrl := 2, name := 9, power := 0, tough := 0, damage := 0
             dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.battle
             siege := true } }
    let attacker : GO := {
      owner := 0, zone := .battlefield
      p := { id := 5, ctrl := 0, name := 5, power := 3, tough := 3, damage := 0
             dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }
    let g : Game := { objs := [attacker, battle], pls := List.replicate 4 player, fresh := 10 }
    let combat : CC := {
      c := { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [] }
      atk := [5], dfd := fun _ => .pl 1, prot := fun _ => some 1 }
    let s : FC := { pos := ⟨1, 0, .damage⟩, cc := combat }
    let options : MP := { rng := fun _ => some 1 }
    let configured := { combat with c.ps.s.g := withCombatRanges g options.rng }
    inR options 4 g 0 1 = true ∧ inR options 4 g 0 2 = false ∧
      atkIn options 4 s 0 (.battle 9) = true ∧
      reselectionInRange options 4 combat (5, .battle 9) = true ∧
      reatkOK configured (5, .battle 9) = true ∧
      targetInRange options 4 s 0 (.obj 9) = true ∧
      mgate options 4 s (.castC 12 0 0 [.obj 9] none [] [] false) = true := by decide

section thms
variable {M : MP} {R : Rules} {ctr cpy : (Nat × Nat) → Option Nat} {dest : Nat → Zone}
  {tgt : (Nat × Nat) → List Tgt} {legal : Game → Tgt → Bool} {X : RCtx} {a : Bool} {s : FC}

/-- 801.3: a creature can't attack a player outside its controller's range of influence -/
theorem atk_out_of_range {as : List (Nat × ATgt)} {c q : Nat} (hm : (c, .pl q) ∈ as)
    (h : inR M R.table.n (gOf s) (declaringController (gOf s) s.pos.active c) q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [attackIn, atkIn, defOf, defOK_inR h]))

/-- 801.3/805.10a/810.7: a creature can't attack a teammate of its controller -/
theorem atk_teammate {as : List (Nat × ATgt)} {c q : Nat} (hm : (c, .pl q) ∈ as)
    (h : M.team (declaringController (gOf s) s.pos.active c) = M.team q) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [attackIn, atkIn, defOf, defOK, h]))

/-- 801.3: only opponents: never its own controller -/
theorem atk_self {as : List (Nat × ATgt)} {c : Nat} (hm : (c, .pl (declaringController (gOf s) s.pos.active c)) ∈ as) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  atk_teammate hm rfl

/-- 801.2d/801.3: a planeswalker can be attacked only if its controller could be -/
theorem atk_pw_out {as : List (Nat × ATgt)} {c i q : Nat} (hm : (c, .pw i) ∈ as)
    (hc : defOf (gOf s) s.cc.prot (.pw i) = some q) (h : defOK M R.table.n (gOf s) (declaringController (gOf s) s.pos.active c) q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [attackIn, atkIn, hc, h]))

/-- 801.2d/801.3: a battle can be attacked only if its protector could be -/
theorem atk_battle_out {as : List (Nat × ATgt)} {c i q : Nat} (hm : (c, .battle i) ∈ as)
    (hc : defOf (gOf s) s.cc.prot (.battle i) = some q) (h : defOK M R.table.n (gOf s) (declaringController (gOf s) s.pos.active c) q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [attackIn, atkIn, hc, h]))

theorem atkIn_some {n s p} {t : ATgt} (h : atkIn M n s p t = true) :
    ∃ q, defOK M n (gOf s) p q = true := by
  simp only [atkIn, Option.any_eq_true] at h
  obtain ⟨q, _, possible⟩ := h
  exact ⟨q, possible⟩

/-- 801.3: if no opponent is within range, creatures that player controls can't attack -/
theorem no_opp_no_attack {as : List (Nat × ATgt)} (hne : as ≠ [])
    (h : ∀ entry ∈ as, ∀ q ∈ ring R.table.n (gOf s),
      defOK M R.table.n (gOf s) (declaringController (gOf s) s.pos.active entry.1) q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s := by
  apply refused
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil as hne
  cases hg : attackIn M R.table.n s x
  · exact all_false (f := attackIn M R.table.n s) hx hg
  · obtain ⟨q, hq⟩ := atkIn_some hg
    have hin : q ∈ ring R.table.n (gOf s) := by
      simp only [defOK, Bool.and_eq_true, decide_eq_true_eq] at hq
      simp only [ring, List.mem_filter, List.mem_range]; exact ⟨hq.1.1.1.1.1, hq.1.1.1.1.2⟩
    rw [h x hx q hin] at hq; exact absurd hq (by simp)

/-- 801.4/801.5a: a spell can't target a player outside its caster's range of influence -/
theorem tgt_pl_out {i md x q : Nat} {tg : List Tgt} {al ad dv fd} (hm : Tgt.pl q ∈ tg)
    (h : inR M R.table.n (gOf s) s.cc.c.ps.holder q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.castC i md x tg al ad dv fd) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [targetInRange, tgtIn, h]))

/-- 801.2/801.4: an object outside the caster's range cannot be targeted. -/
theorem tgt_obj_out {i md x o : Nat} {tg : List Tgt} {al ad dv fd} (hm : Tgt.obj o ∈ tg)
    (h : objectInRange M R.table.n s s.cc.c.ps.holder o = false) :
    mstep M R ctr cpy dest tgt legal X a s (.castC i md x tg al ad dv fd) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simpa [targetInRange] using h))

/-- 801.4: an ability's chosen targets obey the same range -/
theorem act_tgt_out {pl src k : Nat} {cs : List Nat} {tg : List Tgt} {q : Nat} (hm : Tgt.pl q ∈ tg)
    (h : inR M R.table.n (gOf s) pl q = false) :
    mstep M R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) (some tg)) = s := by
  apply refused; simp only [mgate, Option.getD_some, Bool.and_eq_false_iff]
  exact Or.inr (all_false hm (by simp [targetInRange, tgtIn, h]))

/-- 801.6: a player can't activate abilities of an object outside their range of influence -/
theorem act_out {pl src k : Nat} {cs : List Nat} {tg : Option (List Tgt)}
    (h : objectInRange M R.table.n s pl src = false) :
    mstep M R ctr cpy dest tgt legal X a s (.m (.act pl src k cs) tg) = s := by
  apply refused; simp [mgate, h]

/-- 801.6 (mana abilities are activated abilities, 605.1a) -/
theorem mana_out {pl src k : Nat} {py : Bool} {tg : Option (List Tgt)}
    (h : objectInRange M R.table.n s pl src = false) :
    mstep M R ctr cpy dest tgt legal X a s (.m (.mana pl src k py) tg) = s := by
  apply refused; simp [mgate, h]

/-- 809.3c: with the Emperor attack rule a player attacks only a player seated next to them -/
theorem adj_only {as : List (Nat × ATgt)} {c q : Nat} (hm : (c, .pl q) ∈ as) (hM : M.adjOnly = true)
    (h : dist (ring R.table.n (gOf s)) (declaringController (gOf s) s.pos.active c) q ≠ 1) :
    mstep M R ctr cpy dest tgt legal X a s (.attack as) = s :=
  refused M R ctr cpy dest tgt legal X a (all_false hm (by simp [attackIn, atkIn, defOf, defOK, hM, h]))

/-- 801.2b: a player may always target themself (the range never refuses it) -/
theorem self_ok {i md x : Nat} {al ad dv fd} :
    mstep M R ctr cpy dest tgt legal X a s (.castC i md x [.pl s.cc.c.ps.holder] al ad dv fd) =
      lstep R ctr cpy dest tgt legal X a s (.castC i md x [.pl s.cc.c.ps.holder] al ad dv fd) := by
  apply accepted_eq
  simp only [mgate, targetInRange, tgtIn, inR, List.all_cons, List.all_nil, Bool.and_true]
  split
  · rfl
  · exact self_in_range _ _ _

/-- 801.1: with the option off (unlimited range) the range never refuses a target -/
theorem off_ok {i md x : Nat} {tg : List Tgt} {al ad dv fd} (hM : ∀ p, M.rng p = none)
    (hc : ∀ o, Tgt.obj o ∈ tg → (ctrlOf (gOf s) o).isSome) :
    mstep M R ctr cpy dest tgt legal X a s (.castC i md x tg al ad dv fd) =
      lstep R ctr cpy dest tgt legal X a s (.castC i md x tg al ad dv fd) := by
  apply accepted_eq
  simp only [mgate, List.all_eq_true]
  intro t ht
  cases t with
  | pl q => simp [targetInRange, tgtIn, inR, hM]
  | obj o =>
    have := hc o ht
    simp only [targetInRange, objectInRange, objIn]; split
    · simp [inR, hM]
    · simp_all

/-- 805.10b/801.3: an attack declaration that changes the game attacks only living opponents
(other team) within range -/
theorem moved_atk {as : List (Nat × ATgt)} (hmv : mstep M R ctr cpy dest tgt legal X a s (.attack as) ≠ s)
    {c q : Nat} (hm : (c, .pl q) ∈ as) : defOK M R.table.n (gOf s) (declaringController (gOf s) s.pos.active c) q = true := by
  cases hg : mgate M R.table.n s (.attack as)
  · exact absurd (refused M R ctr cpy dest tgt legal X a hg) hmv
  · simp only [mgate, List.all_eq_true] at hg; exact hg _ hm

/-- 801.4/801.5a: a cast that changes the game chose only targets within the caster's range -/
theorem moved_tgt {i md x : Nat} {tg : List Tgt} {al ad dv fd}
    (hmv : mstep M R ctr cpy dest tgt legal X a s (.castC i md x tg al ad dv fd) ≠ s) {t : Tgt} (ht : t ∈ tg) :
    targetInRange M R.table.n s s.cc.c.ps.holder t = true := by
  cases hg : mgate M R.table.n s (.castC i md x tg al ad dv fd)
  · exact absurd (refused M R ctr cpy dest tgt legal X a hg) hmv
  · simp only [mgate, List.all_eq_true] at hg; exact hg _ ht
end thms

/-- 809.3a: the Emperor ranges: 2 for an emperor, 1 for a general -/
def empMP (emp : Nat → Bool) (team : Nat → Nat) : MP :=
  { rng := fun p => some (if emp p then 2 else 1), team := team, adjOnly := true }

section emp
variable {R : Rules} {ctr cpy : (Nat × Nat) → Option Nat} {dest : Nat → Zone}
  {tgt : (Nat × Nat) → List Tgt} {legal : Game → Tgt → Bool} {X : RCtx} {a : Bool} {s : FC}

/-- 809.3a: an emperor reaches a player two seats away -/
theorem emp_reach2 {emp team} {i md x q : Nat} {al ad dv fd} (he : emp s.cc.c.ps.holder = true)
    (hd : dist (combatRangeRing R.table.n (gOf s)) s.cc.c.ps.holder q ≤ 2) :
    mstep (empMP emp team) R ctr cpy dest tgt legal X a s (.castC i md x [.pl q] al ad dv fd) =
      lstep R ctr cpy dest tgt legal X a s (.castC i md x [.pl q] al ad dv fd) := by
  apply accepted_eq; simp [mgate, targetInRange, tgtIn, inR, empMP, he, inRange, hd]

/-- 809.3a: a general does not -/
theorem gen_no_reach2 {emp team} {i md x q : Nat} {al ad dv fd} (he : emp s.cc.c.ps.holder = false)
    (hd : dist (combatRangeRing R.table.n (gOf s)) s.cc.c.ps.holder q = 2) :
    mstep (empMP emp team) R ctr cpy dest tgt legal X a s (.castC i md x [.pl q] al ad dv fd) = s := by
  apply refused; simp [mgate, targetInRange, tgtIn, inR, empMP, he, inRange, hd]
end emp

end CR.MultiR102
