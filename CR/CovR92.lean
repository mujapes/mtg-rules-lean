import CR.LandPlayLoop
import CR.LandNoCast
import CR.Zones405
import CR.PhasingLoop
import CR.CovR91
/-!
# R92: turn history on the real machine (unblock-plan row 4) and the R91 leftovers

Hub batch R92: `Game.tlands` (lands played this turn, written by the loop's land play `landC`, reset
when a turn starts), the turn-start resets in `Gm.untapStepG` / `phUntap` (tlands, the active player's
goads 701.15a, the blocked status), and `logC` recording the blocked status (509.1h) in `Game.blkd`
from the declaration's own events. Spells cast and attacks this turn need no field: they are read
from the event log of the turn (`Game.evs.drop Game.tst`, tst set by cleanup 514.2).

* 701.18 / 701.18a  play a land: the conditions (mayLandF), the action (landC: onto the battlefield
  from the hand, no stack, counted), an effect putting a land onto the battlefield is not a play
* 701.18b  play a card = play it as a land or cast it as a spell, whichever is appropriate: the loop
  refuses the other one
* 505.6a   sorcery-timing spells (artifact, creature, enchantment, planeswalker, sorcery: Rules.sorc)
  only in a main phase, only by the active player
* 500.6    abilities that trigger at the beginning of a step trigger as the step begins and wait
  (WG.pend); they are not on the stack yet
* 701.15a  (R91 leftover) the goads a player made end when that player's turn starts
* 509.1h   (R91 leftover) the loop's block declaration records the status in Game.blkd
-/
namespace CR.CovR92
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovR91

variable (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

/-! ## 701.18a play a land -/

/-- 701.18a: the loop accepts a land play exactly when it is a main phase, the active player has
priority, the stack is empty, they have played fewer lands this turn than they may (305.2: one, unless
an effect says otherwise) and the card is a land card in their hand -/
theorem may_play_iff (s : FC) (i : Nat) :
    mayLandF R s i = true ↔
      ((s.pos.step = .main1 ∨ s.pos.step = .main2) ∧ activeLandPriority s = true ∧
        s.cc.c.ps.s.stack.isEmpty = true ∧ landUses s.cc.c.ps.s.g (landActor R s i) < landsAllowed R s.cc.c.ps.s.g (landActor R s i) ∧
        ∃ o, findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i = some o ∧ R.isLand o.p.name = true) := by
  simp only [mayLandF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  cases findPlayableLand R s.cc.c.ps.s.g (landActor R s i) i with
  | none => simp
  | some o => simp [and_assoc]

/-- 701.18a: a land play without those conditions changes nothing -/
theorem play_refused (s : FC) (i : Nat) (hd : s.cc.c.ps.stepDone = false) (h : mayLandF R s i = false) :
    fcstep R ctr cpy dest tgt legal X a s (.land i) = s := by
  simp [fcstep, hd, h]

/-- 701.18a: to play a land is to put it onto the battlefield from the hand: the loop's land play
(landC) of a land card moves it to the battlefield (toBf: a new object, one zone-change event) and
counts one more land played this turn; it does not use the stack and the player keeps priority -/
theorem play_puts (c : CS) (pl i : Nat) (o : GO) (hf : findPlayableLand R c.ps.s.g pl i = some o)
    (hl : R.isLand o.p.name = true) (hd : landDest c.ps.s.g o.p.id o.zone = .battlefield) :
    (landC R c pl i).ps.s.g.objs = (toBf (ReplStack.hookG c.ps.s.g o.p.id (landMods c.ps.s.g o.p.id o.zone)) (landEntryObject pl o)).objs ∧
    (landC R c pl i).ps.s.g.evs = c.ps.s.g.evs ++ [.zone o.p.id c.ps.s.g.fresh o.zone .battlefield] ∧
    (landC R c pl i).ps.s.g.tlands = c.ps.s.g.tlands + 1 ∧
    (landC R c pl i).ps.s.stack = c.ps.s.stack ∧ (landC R c pl i).ps.holder = c.ps.holder := by
  simp only [landC, hf, hl, ite_true, hd, ne_eq, not_true_eq_false, ite_false]
  by_cases exile : o.zone = .exile <;> simp [toBf, landEntryObject, exile, ReplStack.hookG]

/-- 701.18a: a land input that is not a land card in that player's hand plays nothing -/
theorem play_only_land (c : CS) (pl i : Nat)
    (h : ∀ o, findPlayableLand R c.ps.s.g pl i = some o → R.isLand o.p.name = false) : landC R c pl i = c := by
  unfold landC
  cases hf : findPlayableLand R c.ps.s.g pl i with
  | none => rfl
  | some o => simp [h o hf]

/-- 701.18a: "haven't played a land this turn": the standalone turn-start action resets the count. In the full
loop, the turn transition resets it before the phasing and untap actions -/
theorem turn_resets (ap : Nat) (g : Game) (p : TurnPos) (hp : p.step = .untap) :
    (untapStepG ap g).tlands = 0 ∧ (phUntap ap g).tlands = g.tlands ∧ (enter p g).tlands = 0 ∧
      (enterP p g).tlands = g.tlands := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [enter, hp]; rfl
  · simp only [enterP, hp, ite_true]; rfl

/-- 701.18a: putting a card onto the battlefield as the result of a spell or ability (the board
operation behind EffI.putOnto) is not playing a land: the count of lands played does not move -/
theorem mvBf_tlands (g : Game) (t : Nat) : (mvBf g t).tlands = g.tlands := by
  have h0 : (mvBf0 g t).tlands = g.tlands := by
    unfold mvBf0 moveFirst; split <;> rfl
  unfold mvBf; split
  · exact h0
  · exact h0

theorem attachG_tlands (g : Game) (a t : Nat) : (attachG g a t).tlands = g.tlands := by
  rcases attachG_cases g a t with e | e <;> rw [e]; rfl

theorem put_not_play (g : Game) (t h : Nat) : (putOnto g t h).tlands = g.tlands := by
  rcases putOnto_cases g t h with e | e | e <;> rw [e]
  · exact mvBf_tlands g t
  · rw [attachG_tlands]; exact mvBf_tlands g t

/-! ## 701.18b play a card -/

/-- 701.18b: to play a card is to play it as a land or to cast it as a spell, whichever is
appropriate: for a land card the cast move changes nothing (305.9), for a nonland card the land
play changes nothing -/
theorem play_card (c : CS) (pl i : Nat) (o : GO) (hh : findHand c.ps.s.g pl i = some o)
    (hc : findCast c.ps.s.g pl i = some o) :
    (R.isLand o.p.name = true → (Move.cast pl i).apply R c = c) ∧
    (R.isLand o.p.name = false → landC R c pl i = c) := by
  refine ⟨fun hl => LandNoCast.cast_land_refused R c pl i o hc hl, fun hl => ?_⟩
  exact play_only_land R c pl i (fun o' ho' => by rw [findPlayableLand_of_hand R _ _ _ _ hh] at ho'; cases ho'; exact hl)

/-! ## 505.6a main phase: sorcery-timing spells -/

/-- 505.6a: outside a main phase a spell with sorcery timing (Rules.sorc: artifact, creature,
enchantment, planeswalker, sorcery without flash) cannot be cast: the core cast changes nothing
(unless an effect is letting the player cast that object right now, 608.2g Game.fcast) -/
theorem main_phase_only (cost : Nat → Cost) (sorc : Nat → Bool) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hs : sorc o.p.name = true)
    (hfree : freeFor c.ps.s.g pl i = false) : Gm.cast cost sorc false c pl i = c := by
  unfold Gm.cast
  split
  · rfl
  · simp [hf, hfree, hs, CR.mayCast]

/-- 505.6a: "the active player may cast these spells": a player who is not the active player cannot -/
theorem active_player_only (cost : Nat → Cost) (sorc : Nat → Bool) (mp : Bool) (c : CS) (pl i : Nat) (o : GO)
    (hf : findCast c.ps.s.g pl i = some o) (hs : sorc o.p.name = true)
    (hfree : freeFor c.ps.s.g pl i = false) (hp : seatAllowed c.ps.s.g c.ps.active pl = false) : Gm.cast cost sorc mp c pl i = c := by
  unfold Gm.cast
  split
  · rfl
  · simp [hf, hfree, hs, CR.mayCast, hp]

/-- 505.6a: a spell without sorcery timing is not held to the main phase by this rule -/
theorem instant_any_phase (mp own empty : Bool) : CR.mayCast false mp own empty = true := rfl

/-! ## 500.6 beginning-of-step triggers -/

/-- 500.6: when a step or phase begins (the loop's begT on its begin event), every ability that
triggers on that event triggers: it is among the waiting abilities (WG.pend), together with all that
waited before; nothing is put on the stack at this point (the waiting abilities go there the next
time a player would receive priority, 117.5 / 603.3b: the window, CR/GameWin) -/
theorem begin_triggers (abil : GO → List GPat) (p : TurnPos) (s : WG) (mo : List Event)
    (w : Waiting (Nat × Nat))
    (hw : w ∈ collect abil s.g s.g (Event.begin (stepCode p.step) p.active :: mo)) :
    w ∈ (begT abil p s (fun _ => []) (fun _ => false) mo).pend ∧
    (∀ v ∈ s.pend, v ∈ (begT abil p s (fun _ => []) (fun _ => false) mo).pend) ∧
    (begT abil p s (fun _ => []) (fun _ => false) mo).stack = s.stack := by
  rw [PhasingLoop.begT_plain]
  exact ⟨by simp [hw], fun v hv => by simp [hv], rfl⟩

/-! ## 701.15a goad ends at the goader's next turn (R91 leftover) -/

/-- 701.15a: goad made by a player expires as that player's turn begins,
including the shared turn of their team. -/
theorem goad_over (ap : Nat) (g : Game) :
    (∀ e ∈ (untapStepG ap g).goad, e.2.1 ≠ ap) ∧
    (∀ l n (p : TurnPos) (fs : FS), p.turn ≠ fs.pos.turn →
      ∀ e ∈ (withXqT l n p fs).g.goad, seatAllowed fs.ps.s.g p.active e.2.1 = false) := by
  constructor
  · intro e he
    simp only [untapStepG, List.mem_filter, bne_iff_ne] at he
    exact he.2
  · intro l n p fs h e he
    have hp : (p.turn != fs.pos.turn) = true := by simp [h]
    simp only [withXqT, hp, ite_true, List.mem_filter, Bool.not_eq_true'] at he
    have remaining := he.2
    unfold nextTurnDeadline at remaining
    simp only [Bool.or_eq_false_iff] at remaining
    have different : p.active ≠ e.2.1 := by simpa using remaining.1.1
    simp [seatAllowed, different, Bool.and_assoc, remaining.1.2]

/-- 800.4m: crossing the goading player's missed turn expires their goad. -/
theorem goad_ends_at_missed_turn (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (newTurn : p.turn ≠ fs.pos.turn) (e : Nat × Nat × Nat)
    (missed : e.2.1 ∈ crossedDepartures fs.ps.s.g n fs.pos p) :
    e ∉ (withXqT l n p fs).g.goad := by
  simp [withXqT, newTurn, nextTurnDeadline, missed]

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { live with lost := true }
  let g : Game := { objs := [], pls := [live, lost, live], fresh := 5, goad := [(3, 1, 0), (4, 0, 0)] }
  let previous : FS :=
    { pos := ⟨1, 0, .cleanup⟩, ps := { s := { g }, active := 0, holder := 0, passes := 0 } }
  let next := (withXqT [] 3 ⟨2, 2, .untap⟩ previous).g
  let extra := (withXqT [] 3 ⟨2, 2, .untap⟩ { previous with ps.s.g.xturns := [2] }).g
  next.goad == [(4, 0, 0)] && extra.goad == g.goad

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let lost := { live with lost := true }
  let g : Game :=
    { objs := [], pls := [live, live, lost, lost, live, live], fresh := 5,
      team := some (fun seat => seat / 2), sharedTurnOption := true,
      goad := [(1, 2, 0), (2, 3, 0), (3, 0, 0), (4, 5, 0)] }
  let previous : FS :=
    { pos := ⟨1, 0, .cleanup⟩, ps := { s := { g }, active := 0, holder := 0, passes := 0 } }
  let next := (withXqT [] 6 ⟨2, 4, .untap⟩ previous).g
  let extra := (withXqT [] 6 ⟨2, 4, .untap⟩ { previous with ps.s.g.xturns := [4] }).g
  next.goad == [(3, 0, 0)] && extra.goad == [(1, 2, 0), (2, 3, 0), (3, 0, 0)]

/-- 701.15a: a creature goaded only by ap is no longer goaded once ap's turn has started -/
theorem goad_ends_loop (ap c : Nat) (g : Game) (h : ∀ e ∈ g.goad, e.1 = c → e.2.1 = ap) :
    goaded (untapStepG ap g) c = false := by
  simp only [goaded, untapStepG, List.any_eq_false, List.mem_filter]
  intro e ⟨he, hp⟩ hc; simp at hc; have := h e he hc; simp [this] at hp

/-- 701.15a/701.15c: the goads other players made are still there when ap's turn starts -/
theorem goad_others_stay (ap : Nat) (g : Game) (e : Nat × Nat × Nat) (he : e ∈ g.goad) (hp : e.2.1 ≠ ap) :
    e ∈ (untapStepG ap g).goad := by
  simp only [untapStepG, List.mem_filter, bne_iff_ne]; exact ⟨he, hp⟩

/-- the loop's turn start is the stated reset (Gm.turnStartG) on the three fields -/
theorem untap_is_turn_start (ap : Nat) (g : Game) :
    (untapStepG ap g).tlands = (turnStartG ap g).tlands ∧ (untapStepG ap g).goad = (turnStartG ap g).goad ∧
      (untapStepG ap g).blkd = (turnStartG ap g).blkd := ⟨rfl, rfl, rfl⟩

/-! ## 509.1h the loop records the blocked status (R91 leftover) -/

theorem blkOf_blocked (a : Nat) : ∀ es : List Event, Event.becomesBlocked a ∈ es → (a, true) ∈ blkOf es
  | [], h => by cases h
  | e :: es, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [blkOf]
    · have ih := blkOf_blocked a es h
      cases e <;> simp [blkOf, ih]

theorem blkOf_unblocked (a : Nat) : ∀ es : List Event, Event.unblocked a ∈ es → (a, false) ∈ blkOf es
  | [], h => by cases h
  | e :: es, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [blkOf]
    · have ih := blkOf_unblocked a es h
      cases e <;> simp [blkOf, ih]

/-- 509.1h: the log step of every combat move (logC, inside CMove.apply) writes the status its
events fix: an attacker that becomes blocked is recorded blocked, one the declaration leaves without
a blocker is recorded unblocked; what was recorded before stays -/
theorem log_records (es : List Event) (s : CC) (a : Nat) :
    (Event.becomesBlocked a ∈ es → (a, true) ∈ (logC es s).c.ps.s.g.blkd) ∧
    (Event.unblocked a ∈ es → (a, false) ∈ (logC es s).c.ps.s.g.blkd) ∧
    (∀ x ∈ s.c.ps.s.g.blkd, x ∈ (logC es s).c.ps.s.g.blkd) := by
  have he : ∀ e : Event, e ∈ es → es.isEmpty = false := by
    intro e h; cases es with
    | nil => cases h
    | cons _ _ => rfl
  refine ⟨fun h => ?_, fun h => ?_, fun x hx => ?_⟩
  · simp only [logC, setGame, he _ h]; exact List.mem_append_right _ (blkOf_blocked a es h)
  · simp only [logC, setGame, he _ h]; exact List.mem_append_right _ (blkOf_unblocked a es h)
  · simp only [logC, setGame]; split
    · exact hx
    · exact List.mem_append_left _ hx

/-- 509.1h: the real block declaration (CMove.apply on a block move): every attacker its events
report as blocked / unblocked has that status in Game.blkd afterwards -/
theorem block_move_records (dp : Nat) (B : List (Nat × Nat)) (s : CC) (a : Nat) :
    let s1 := (CMove.block dp B).apply0 R ctr cpy dest tgt legal X s
    (Event.becomesBlocked a ∈ declEvs (.block dp B) s s1 →
        (a, true) ∈ ((CMove.block dp B).apply R ctr cpy dest tgt legal X s).c.ps.s.g.blkd) ∧
    (Event.unblocked a ∈ declEvs (.block dp B) s s1 →
        (a, false) ∈ ((CMove.block dp B).apply R ctr cpy dest tgt legal X s).c.ps.s.g.blkd) := by
  intro s1
  have e : ((CMove.block dp B).apply R ctr cpy dest tgt legal X s).c.ps.s.g.blkd =
      (logC (declEvs (.block dp B) s s1) s1).c.ps.s.g.blkd := rfl
  rw [e]
  exact ⟨(log_records _ s1 a).1, (log_records _ s1 a).2.1⟩

/-! ## this turn's history from the event log (no extra field) -/

/-- 500.1: the events of the current turn (Game.tst: where the turn's events begin, set by cleanup) -/
def turnEvs (g : Game) : List Event := g.evs.drop g.tst

/-- creature c was declared as an attacker this turn (508.3a event) -/
def attackedThisTurn (g : Game) (c : Nat) : Bool :=
  (turnEvs g).any (fun e => match e with | .attacks o => o == c | _ => false)

/-- how many spells pl has cast this turn (601.2i event) -/
def castsThisTurn (g : Game) (pl : Nat) : Nat :=
  ((turnEvs g).filter (fun e => match e with | .cast _ _ ctl => ctl == pl | _ => false)).length

/-- 514.2: after the cleanup step's action the turn history is empty: nothing has attacked and no
spell has been cast in the turn that follows -/
theorem history_resets (g : Game) (c pl : Nat) :
    turnEvs (cleanupG g) = [] ∧ attackedThisTurn (cleanupG g) c = false ∧ castsThisTurn (cleanupG g) pl = 0 := by
  have h : turnEvs (cleanupG g) = [] := by
    show (cleanupG g).evs.drop (cleanupG g).tst = []
    have e1 : (cleanupG g).evs = g.evs := rfl
    have e2 : (cleanupG g).tst = g.evs.length := rfl
    rw [e1, e2]; exact List.drop_length
  simp [attackedThisTurn, castsThisTurn, h]

/-- an event logged during the turn is part of its history -/
theorem history_grows (g : Game) (es : List Event) (h : g.tst ≤ g.evs.length) :
    turnEvs { g with evs := g.evs ++ es } = turnEvs g ++ es := by
  show (g.evs ++ es).drop g.tst = g.evs.drop g.tst ++ es
  exact List.drop_append_of_le_length h

/-- 508.3a: once the declaration's `attacks c` event is logged, c has attacked this turn -/
theorem attacked_after (g : Game) (c : Nat) (es : List Event) (h : g.tst ≤ g.evs.length)
    (hc : Event.attacks c ∈ es) : attackedThisTurn { g with evs := g.evs ++ es } c = true := by
  simp only [attackedThisTurn, history_grows g es h, List.any_append, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨_, hc, by simp⟩

end CR.CovR92
