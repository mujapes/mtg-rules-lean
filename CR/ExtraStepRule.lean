import CR.GameValidAllP2
/-!
# 500.8-500.10a, 505.1a: steps and phases added by effects (R22, GAPS 316)

R22 hub edit: the loop's next turn position `pnext` takes an added step or phase (Rules.extra,
card data) only if it lies in the current turn (`extraOK`: same turn number,
same active player or shared-turn team), and labels an added main phase after the first one as postcombat (`extraLabel`).

* 500.8/500.10  an added step comes right after the current one, in the same turn (extra_taken,
                extra_turn, extra_active)
* 500.10a       an extra step for another turn (another side or turn number)
                adds nothing: the turn advances normally (extra_other_ignored)
* 505.1a        an added main phase after the precombat main phase is a postcombat main phase
                (extra_main_post); the first main phase stays precombat (extra_main_pre)
* 500.9 (R26) several added after the same step (Rules.extras, creation order) are taken most recent first,
  the older ones queued in Game.xq (extras_newest_first, extras_queued, extras_two, advStepX_xq_skip)
-/
namespace CR.ExtraStepRule
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- 805.8: one effect adds one repeat of the current step to a shared
turn even when it names more than one member of its active team. -/
def queueRepeatedStep (current : TurnPos) (recipients : List Nat) (g : Game) : Game :=
  if g.apl == current.active && recipients.any (fun player =>
      liveP g player && seatAllowed g current.active player) then
    { g with xq := current :: g.xq }
  else g

def repeatStepForPlayers (current : TurnPos) (recipients : List Nat) : EffI :=
  .book (queueRepeatedStep current recipients) (fun g => by
    unfold queueRepeatedStep
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem repeatStepForPlayers_once (current : TurnPos) (recipients : List Nat) (g : Game)
    (active : g.apl = current.active)
    (selected : ∃ player ∈ recipients, liveP g player = true ∧ seatAllowed g current.active player = true) :
    ((repeatStepForPlayers current recipients).run g).xq = current :: g.xq := by
  have chosen : recipients.any (fun player => liveP g player && seatAllowed g current.active player) = true := by
    simpa [List.any_eq_true, Bool.and_eq_true] using selected
  simp [repeatStepForPlayers, EffI.run, queueRepeatedStep, active, chosen]

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let team := fun (seat : Nat) => seat / 2
  let game : Game :=
    { objs := [], pls := List.replicate 4 player, fresh := 0, team := some team, sharedTurnOption := true }
  let current : TurnPos := ⟨1, 0, .upkeep⟩
  let queued := (repeatStepForPlayers current [0, 1]).run game
  let opponent := (repeatStepForPlayers current [2, 3]).run game
  let rules : Rules :=
    { table := ⟨4, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => { colored := {}, generic := 0 }, sorc := fun _ => false,
      ab := fun _ => [], mab := fun _ => [], main := true }
  let state : FS := { pos := current, ps := { s := { g := queued }, active := 0, holder := 0, passes := 0 } }
  queued.xq.length == 1 && opponent.xq.isEmpty &&
    (pnext rules false state).step == .upkeep && (pnextQ rules false state).2.isEmpty

theorem extra_taken (R : Rules) (att : Bool) (fs : FS) (q : TurnPos)
    (hc : (fs.pos.step = .cleanup && fs.again) = false) (he : R.extra fs.pos = some q) (hx : xqueue R fs = [])
    (hn : q.active < R.table.n) (hk : extraOK fs.ps.s.g fs.pos q = true) :
    pnext R att fs = extraLabel fs.pos { q with active := fs.pos.active } := by
  simp [pnext, pnextQ, hx, hc, he, extraForTurn, hn, hk]

theorem extra_other_ignored (R : Rules) (att : Bool) (fs : FS) (q : TurnPos)
    (hc : (fs.pos.step = .cleanup && fs.again) = false) (he : R.extra fs.pos = some q) (hx : xqueue R fs = [])
    (hk : extraOK fs.ps.s.g fs.pos q = false) :
    pnext R att fs = advanceG R.table.n fs.ps.s.g att fs.pos := by
  simp [pnext, pnextQ, hx, hc, he, extraForTurn, hk]



/-- 500.8: an added step is in the current turn -/
theorem extra_turn (g : Game) (cur q : TurnPos) (hk : extraOK g cur q = true) : (extraLabel cur q).turn = cur.turn := by
  rw [extraLabel_turn]; simp [extraOK] at hk; exact hk.1

/-- 500.10a, 805.8: an added step keeps the current active seat. -/
theorem extra_active (g : Game) (n : Nat) (cur q step : TurnPos)
    (hk : extraForTurn g n cur q = some step) : (extraLabel cur step).active = cur.active := by
  rw [extraLabel_active, extraForTurn_active g n cur q step hk]

/-- 505.1a: an added main phase after the first main phase is postcombat -/
theorem extra_main_post (cur q : TurnPos) (hq : q.step = .main1) (hp : pastMain1 cur.step = true) :
    (extraLabel cur q).step = .main2 := by
  simp [extraLabel, hq, hp]

/-- 505.1a: before the first main phase is over nothing is relabelled -/
theorem extra_main_pre (cur q : TurnPos) (hp : pastMain1 cur.step = false) : extraLabel cur q = q := by
  simp [extraLabel, hp]

/-- 505.1a: a non-main step keeps its label -/
theorem extra_nonmain (cur q : TurnPos) (hq : q.step ≠ .main1) : extraLabel cur q = q := by
  simp [extraLabel, hq]


/-! ## 500.9 (R26): several steps added after the same step, most recent first -/

/-- 500.9: with nothing queued, the step added most recently after the current one (last in
creation order, kept if it is in this turn) is taken first; the rest stay queued -/
theorem extras_newest_first (R : Rules) (att : Bool) (fs : FS) (q : TurnPos) (rest : List TurnPos)
    (hc : (fs.pos.step = .cleanup && fs.again) = false) (hq : fs.ps.s.g.xq = [])
    (hl : (R.extras fs.pos).reverse.filterMap (extraForTurn fs.ps.s.g R.table.n fs.pos) = q :: rest) :
    pnextQ R att fs = (extraLabel fs.pos q, rest) := by
  have hx : xqueue R fs = q :: rest := by simp only [xqueue, hq, List.isEmpty_nil, if_true]; exact hl
  simp only [pnextQ, hc, Bool.false_eq_true, if_false, hx]

/-- 500.9: the older added steps stay queued and are taken next, in order (newest first) -/
theorem extras_queued (R : Rules) (att : Bool) (fs : FS) (q : TurnPos) (rest : List TurnPos)
    (hc : (fs.pos.step = .cleanup && fs.again) = false) (hn : fs.ps.s.g.xq ≠ [])
    (hl : fs.ps.s.g.xq.filterMap (extraForTurn fs.ps.s.g R.table.n fs.pos) = q :: rest) :
    pnextQ R att fs = (extraLabel fs.pos q, rest) := by
  have he : fs.ps.s.g.xq.isEmpty = false := by cases h : fs.ps.s.g.xq <;> simp_all
  have hx : xqueue R fs = q :: rest := by simp only [xqueue, he, Bool.false_eq_true, if_false]; exact hl
  simp only [pnextQ, hc, Bool.false_eq_true, if_false, hx]

/-- two steps added after the same step (a first, then b): b is taken first, then a -/
theorem extras_two (R : Rules) (fs : FS) (a b a' b' : TurnPos)
    (hq : fs.ps.s.g.xq = []) (he : R.extras fs.pos = [a, b])
    (ha : extraForTurn fs.ps.s.g R.table.n fs.pos a = some a')
    (hb : extraForTurn fs.ps.s.g R.table.n fs.pos b = some b') :
    xqueue R fs = [b', a'] := by
  simp [xqueue, hq, he, ha, hb]

/-- the step advance writes the rest of the queue back into the game (it persists across steps) -/
theorem advStepX_xq_skip (R : Rules) (X : RCtx) (att : Bool) (fs : FS) (hs : skipsAt R att fs = true) :
    (advStepX R X att fs).ps.s.g.xq = (pnextQ R att fs).2 := by
  simp [advStepX, hs, withXqT, ReplGame.skipWb]

end CR.ExtraStepRule
