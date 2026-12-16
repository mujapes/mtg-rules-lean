import CR.GameValidAllP5
import CR.FaceDown
/-!
# 116.2b / 708.8 / 702.37e: turning a face-down permanent face up is a special action of the loop (R21)

R21 hub edit: loop input `FIn.up pl i` (GameValidAllP1), accepted by `fcstep` only while a player
holds priority (not in a step with no priority) when pl is the priority holder (116.2b "any time
they have priority") and `upOK` holds: i is on the battlefield, controlled by pl, recorded face down
in `Game.down` (708), and `Rules.mayUp` says its own turn-face-up procedure is available and paid
(702.37e morph / 702.168d disguise / 701.40b manifest / 701.58b cloak: card data + payment choice).
The action changes the face and timestamp in place, logs a face-up event, and does not use the stack
(116.2b/708.8). The usual SBA/trigger check follows (117.5); pl keeps priority
(116.3: the holder is not changed).
-/
namespace CR.FaceUpLoop
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- the loop's face-up edit is the face-down module's turnUp on the face-down record -/
theorem upG_eq_turnUp (g : Game) (i : Nat) (single : ∀ j, attachedFaceComponent g i j = false) :
    (upG g i).down = (Gm.turnUp g i).down := by
  simp [upG, StickerClock.renew, withoutFaceDownGroup, turnUp, single]

/-- 708.8: same objects in the same zones (no zone change, so no new object, 400.7) and no event (no ETB) -/
theorem upG_objs (g : Game) (i : Nat) :
    (upG g i).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧ (upG g i).evs = g.evs :=
  ⟨stampG_idz g i, rfl⟩

/-- The ordinary completed turn logs its own event. The special
action passes that event to the same collector as any other action. -/
theorem upBoard_plain_event (R : Rules) (g : Game) (i : Nat) (ordinary : R.upMega g i = false) :
    (upBoard R g i).evs = g.evs ++ [faceUpEvent i] := by
  simp [upBoard, ordinary, turnUpLogged]

/-- 613.7f: turning face up gives the same permanent the current timestamp. -/
theorem upG_ts (g : Game) (o : GO) (ho : o ∈ g.objs) :
    revealUp g o ∈ (upG g o.p.id).objs ∧ (revealUp g o).p.ts = g.fresh := by
  refine ⟨?_, rfl⟩
  simp only [upG, StickerClock.renew, stampG, List.mem_map]
  exact ⟨o, ho, by simp⟩

/-- 712.12a: the permanent that turns face up has no back-face marker. -/
theorem upG_front (g : Game) (i : Nat) : (upG g i).tback.any (·.1 == i) = false := by
  simp only [upG, StickerClock.renew, List.any_eq_false, List.mem_filter]
  intro row mem
  simpa using mem.2

/-- An uncopied double-faced card reveals the front-face name supplied by its card data. -/
theorem revealUp_front_name (g : Game) (o : GO) (front : SB.Perm)
    (dfc : o.lay = Lay.tdfc ∨ o.lay = Lay.mdfc)
    (uncopied : o.cvo = none) (printed : o.nrm = some front) :
    (revealUp g o).p.name = front.name := by
  rcases dfc with h | h <;> simp [revealUp, h, uncopied, frontValues, nrmP, printed, wear]

/-- Any later face-up action starts at a strictly greater timestamp. -/
theorem upG_fresh (g : Game) (i : Nat) : g.fresh < (upG g i).fresh :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (upG_fresh_le g i)

theorem upG_ts_other (g : Game) (i : Nat) (o : GO) (ho : o ∈ (upG g i).objs) (h : o.p.id ≠ i) : o ∈ g.objs := by
  simp only [upG, StickerClock.renew, stampG, List.mem_map] at ho
  obtain ⟨x, hx, e⟩ := ho
  by_cases hi : x.p.id = i
  · simp only [hi, beq_self_eq_true, if_true] at e
    exact (h (e ▸ (revealUp_kept g x).1.trans hi)).elim
  · simp [hi] at e; exact e ▸ hx

/-- 708.8: after the action i is no longer face down -/
theorem upG_up (g : Game) (i : Nat) : (upG g i).down.any (·.1 == i) = false := by
  simp only [upG, StickerClock.renew, withoutFaceDownGroup, List.any_eq_false, List.mem_filter, Bool.and_eq_true]
  intro x hx; simpa using hx.2.1

/-- Objects outside this merged permanent retain their face-down profiles. -/
theorem upG_other (g : Game) (i j : Nat) (h : j ≠ i)
    (other : attachedFaceComponent g i j = false) : downOf (upG g i) j = downOf g j := by
  have key : ∀ l : List (Nat × (Int × Int) × Nat),
      (l.filter (fun row => row.1 != i && !attachedFaceComponent g i row.1)).find? (·.1 == j) =
        l.find? (·.1 == j) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x.1 = j
      · simp [List.filter_cons, List.find?_cons, hx, h, other]
      · cases keep : (x.1 != i && !attachedFaceComponent g i x.1) <;>
          simp [List.filter_cons, List.find?_cons, hx, keep, ih]
  simp only [downOf, upG, StickerClock.renew, withoutFaceDownGroup, key]

theorem upG_component_face_up (g : Game) (i j : Nat) (part : attachedFaceComponent g i j = true) :
    downOf (upG g i) j = none := by
  simp only [downOf, upG, StickerClock.renew, withoutFaceDownGroup]
  rw [Option.map_eq_none_iff]
  apply List.find?_eq_none.mpr
  intro row mem
  have kept := (List.mem_filter.mp mem).2
  by_cases atComponent : row.1 = j
  · simp [atComponent, part] at kept
  · simp [atComponent]

/-- 708.8 with 708.2: turned face up, its base characteristics are the printed ones again -/
theorem up_printed (base : Nat → Int × Int) (g : Game) (i : Nat) : baseFD base (upG g i) i = base i := by
  have absent : ((upG g i).down.find? (·.1 == i)) = none := by
    exact List.find?_eq_none.mpr (List.any_eq_false.mp (upG_up g i))
  simp [baseFD, downOf, absent]

/-- 116.2b: the action uses no stack: the board edit leaves the stack and the priority holder as they are -/
theorem up_no_stack (c : CS) (i : Nat) :
    (setGame (upG c.ps.s.g i) c).ps.s.stack = c.ps.s.stack ∧ (setGame (upG c.ps.s.g i) c).ps.holder = c.ps.holder :=
  ⟨rfl, rfl⟩

/-- the loop's step on `FIn.up` while players have priority -/
theorem fcstep_up (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) =
      if seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl && upOK R s.cc.c.ps.s.g pl i && (upPay R s.cc.c pl i).isSome then
        { s with cc := (CMove.t (.check R.table.n s.pos.active)).apply R ctr cpy dest tgt legal X
                         (upReady R s.cc pl i) }
      else s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false]

/-- 116.2b: a player without priority can't turn anything face up -/
theorem up_needs_priority (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hp : seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  have : (seatAllowed s.cc.c.ps.s.g s.cc.c.ps.holder pl) = false := by simpa using hp
  simp [this]

/-- 702.37e: only a permanent recorded face down can be turned face up -/
theorem up_needs_down (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : s.cc.c.ps.s.g.down.any (·.1 == i) = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  simp [upOK, hn]

/-- 702.37e: only its controller turns it face up, and only on the battlefield -/
theorem up_needs_control (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hn : ∀ o ∈ s.cc.c.ps.s.g.objs, o.p.id = i → onBf o = true → o.p.ctrl ≠ pl) :
    fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  have : s.cc.c.ps.s.g.objs.any (fun o => o.p.id == i && onBf o && o.p.ctrl == pl) = false := by
    rw [List.any_eq_false]; intro o ho hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hn o ho hc.1.1 hc.1.2 hc.2
  simp [upOK, this]

/-- 702.37e: no available (or unpaid) procedure, no turning face up -/
theorem up_needs_procedure (R ctr cpy dest tgt legal X a) (s : FC) (pl i : Nat) (hd : s.cc.c.ps.stepDone = false)
    (hm : R.mayUp s.cc.c.ps.s.g i = false) : fcstep R ctr cpy dest tgt legal X a s (.up pl i) = s := by
  rw [fcstep_up R ctr cpy dest tgt legal X a s pl i hd]
  simp [upOK, hm]

private def turnByEffect (source : Nat) : EffI :=
  .gen (fun g o => if o.p.id == source then revealUp g o else o)
    (fun g => { turnUpLogged g source with objs := g.objs })
    (fun g o => by
      by_cases same : o.p.id = source
      · simpa [same] using revealUp_kept g o
      · simp [same])
    (fun g => ⟨rfl, Nat.le_trans (Nat.le_succ _) (upG_fresh_le g source), rfl, rfl, rfl⟩)

private theorem turnByEffect_run (g : Game) (source : Nat) :
    (turnByEffect source).run g = turnUpLogged g source := rfl

/-- The represented card determines whether attempting to turn
this permanent face up can succeed. -/
def turnPrintedFace (o : GO) : SB.Perm :=
  if o.lay == Lay.tdfc || o.lay == Lay.mdfc then o.nrm.getD (o.cvo.getD o.p)
  else o.cvo.getD o.p

/-- 701.40g and 701.58g: reveal the instant or sorcery in place. A
subsequent instruction can reveal the same card again. -/
def revealFailedTurn (g : Game) (source : Nat) : Game :=
  if (RevealLoop.revealed g).contains (source : Int) then
    Ext.emit g RevealLoop.revTag [(source : Int)]
  else RevealLoop.revealOne g source

theorem revealFailedTurn_book (source : Nat) : BookOnly (fun g => revealFailedTurn g source) := by
  intro g
  dsimp only
  unfold revealFailedTurn
  split
  · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · have same := RevealLoop.revealOne_book g source
    exact ⟨same.1, Nat.le_of_eq same.2.1.symm, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1⟩

theorem revealFailedTurn_only_reveal (g : Game) (source : Nat) :
    (revealFailedTurn g source).evs = g.evs ++ [.ext RevealLoop.revTag [(source : Int)]] := by
  unfold revealFailedTurn RevealLoop.revealOne
  split <;> simp_all [Ext.emit, Ext.put]

/-- 731.2g: reveal the represented cards without turning the
merged permanent or any of its components face up. -/
def revealBlockedTurn (g : Game) (source : Nat) : Game :=
  let components := (g.objs.filter (fun o => o.partOf == some source)).map (·.p.id)
  components.foldl RevealLoop.revealOne (revealFailedTurn g source)

theorem revealBlockedTurn_book (source : Nat) : BookOnly (fun g => revealBlockedTurn g source) := by
  intro g
  let original := revealFailedTurn g source
  have root := revealFailedTurn_book source g
  have components := RevealLoop.foldl_book
    ((g.objs.filter (fun o => o.partOf == some source)).map (·.p.id)) original
  exact ⟨components.1.trans root.1,
    Nat.le_trans root.2.1 (Nat.le_of_eq components.2.1.symm),
    components.2.2.1.trans root.2.2.1,
    components.2.2.2.1.trans root.2.2.2.1,
    components.2.2.2.2.1.trans root.2.2.2.2⟩

def turnPermanentUp (source : Nat) : EffI :=
  .look (fun g =>
    if downNow g source then
      ((findBf g source).map fun o => if (turnPrintedFace o).nonperm || instantOrSorceryComponent g source then 1 else 2).getD 0
    else 0) fun action =>
      if action = 2 then turnByEffect source
      else if action = 1 then .book (fun g => revealBlockedTurn g source) (revealBlockedTurn_book source)
      else .prims 0 []

/-- 708.11: read the characteristics the permanent would have face up,
and run its supplied instruction while it is still face down. The usual
turn procedure then checks that the same permanent can still turn. -/
def turnPermanentUpAs (source : Nat) (instruction : SB.Perm → EffI) : EffI :=
  .lookToken (fun g => do
    let card ← findBf g source
    if downNow g source && !(turnPrintedFace card).nonperm && !instantOrSorceryComponent g source then
      let faceUp := upG g source
      (findBf faceUp source).map fun permanent => l1 faceUp permanent.p
    else none) fun profile =>
      match profile with
      | some face => .seq (instruction face) (turnPermanentUp source)
      | none => turnPermanentUp source

theorem turn_as_instruction_first (g : Game) (source : Nat) (instruction : SB.Perm → EffI)
    (card permanent : GO) (down : downNow g source = true) (found : findBf g source = some card)
    (valid : (turnPrintedFace card).nonperm = false)
    (components : instantOrSorceryComponent g source = false)
    (prospective : findBf (upG g source) source = some permanent) :
    let faceUp := upG g source
    let after := (ReplGame.replT (instruction (l1 faceUp permanent.p))).run g
    (ReplGame.replT (turnPermanentUpAs source instruction)).run g =
      (ReplGame.replT (turnPermanentUp source)).run after := by
  simp [turnPermanentUpAs, ReplGame.replT, EffI.run, found, down, valid, components, prospective]

theorem turn_as_failed_reveals (g : Game) (source : Nat) (instruction : SB.Perm → EffI)
    (card : GO) (down : downNow g source = true) (found : findBf g source = some card)
    (nonpermanent : (turnPrintedFace card).nonperm = true) :
    (turnPermanentUpAs source instruction).run g = revealBlockedTurn g source := by
  simp [turnPermanentUpAs, turnPermanentUp, EffI.run, found, down, nonpermanent]

theorem turn_instant_or_sorcery_reveals (g : Game) (source : Nat) (o : GO)
    (down : downNow g source = true) (found : findBf g source = some o)
    (nonpermanent : (turnPrintedFace o).nonperm = true) :
    (turnPermanentUp source).run g = revealBlockedTurn g source := by
  simp [turnPermanentUp, EffI.run, down, found, nonpermanent]

theorem instant_or_sorcery_component_reveals (g : Game) (source : Nat) (card : GO)
    (down : downNow g source = true) (found : findBf g source = some card)
    (blocked : instantOrSorceryComponent g source = true) :
    (turnPermanentUp source).run g = revealBlockedTurn g source := by
  simp [turnPermanentUp, EffI.run, down, found, blocked]

theorem revealFailedTurn_keeps_face (g : Game) (source : Nat) :
    (revealFailedTurn g source).down = g.down ∧ (revealFailedTurn g source).fresh = g.fresh := by
  unfold revealFailedTurn
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨(RevealLoop.revealOne_book g source).2.2.2.2.2.2, (RevealLoop.revealOne_book g source).2.1⟩

private def liveHost (g : Game) (o : GO) : SB.Perm :=
  let live := UNow.uNow g.tbase g o o.p.id
  { o.p with ctype := live.ty.ctype, creatureOrBattle := live.ty.cre, subs := live.ty.subs,
             ctrl := live.ctrl, kw := live.kw, color := live.col }

/-- An eligible attachment is checked using the prospective face-up Aura.
This is an attachment choice, so protection matters but target restrictions
such as shroud do not. -/
private theorem revealBlockedTurn_keeps_down (g : Game) (source : Nat) :
    (revealBlockedTurn g source).down = g.down := by
  unfold revealBlockedTurn
  exact (RevealLoop.foldl_book _ _).2.2.2.2.2.trans (revealFailedTurn_keeps_face g source).1

def auraAllowedFaceUp (faceUp : Game) (source : Nat) (target : Tgt) : Bool :=
  (findBf faceUp source).any fun o =>
    let aura := { l1 faceUp o.p with ctrl := ctlLive faceUp o }
    aura.aura && !(faceUp.out.any (·.1 == source)) &&
      enchantTargetOK faceUp (liveHost faceUp) aura target &&
      match target with
      | .obj id => id != source && (findBf faceUp id).any (fun host => !protFrom faceUp host aura)
      | .pl player => !protPl faceUp player aura

def turnAuraAllowed (g : Game) (source : Nat) (target : Tgt) : Bool :=
  auraAllowedFaceUp (upG g source) source target

def auraTurnCandidates (g : Game) (source : Nat) : List Tgt :=
  let faceUp := upG g source
  (((g.objs.filter onBf).map fun o => Tgt.obj o.p.id) ++ (List.range g.pls.length).map Tgt.pl).filter
    (auraAllowedFaceUp faceUp source)

def auraTurnChoice (g : Game) (source key : Nat) : Option Tgt := do
  let o ← findBf g source
  let candidates := auraTurnCandidates g source
  candidates[g.picks (ctlLive g o, key)]?.or candidates.head?

theorem auraTurnChoice_legal (g : Game) (source key : Nat) (target : Tgt)
    (chosen : auraTurnChoice g source key = some target) : turnAuraAllowed g source target = true := by
  unfold auraTurnChoice at chosen
  cases found : findBf g source with
  | none => simp [found] at chosen
  | some o =>
    have mem : target ∈ auraTurnCandidates g source := by
      simp only [found, Option.bind_some] at chosen
      cases index : (auraTurnCandidates g source)[g.picks (ctlLive g o, key)]? with
      | some t =>
        simp [index] at chosen
        exact chosen ▸ List.mem_of_getElem? index
      | none =>
        simp [index] at chosen
        cases candidates : auraTurnCandidates g source with
        | nil => simp [candidates] at chosen
        | cons first rest => simp [candidates] at chosen; exact chosen ▸ List.mem_cons_self ..
    exact (List.mem_filter.mp mem).2

private def stampAuraAttachment (g : Game) (target : Tgt) (o : GO) : GO :=
  match target with
  | .obj id => { o with p := { o.p with attached := some id, attachedPl := none, ts := g.fresh } }
  | .pl player => { o with p := { o.p with attached := none, attachedPl := some player, ts := g.fresh } }

private def attachTurned (source : Nat) (target : Tgt) : EffI :=
  .gen (fun g o => if o.p.id == source && o.zone == .battlefield then stampAuraAttachment g target o else o)
    (fun g => { attachStamped g source (stampAuraAttachment g target) with objs := g.objs })
    (fun g o => by
      cases target <;>
        by_cases same : (o.p.id == source && o.zone == .battlefield) = true <;>
        simp [same, stampAuraAttachment])
    (fun g => ⟨rfl, Nat.le_trans (Nat.le_succ _) (attachStamped_fresh g source (stampAuraAttachment g target)), rfl, rfl, rfl⟩)

private theorem attachTurned_run (g : Game) (source : Nat) (target : Tgt) :
    (attachTurned source target).run g = attachStamped g source (stampAuraAttachment g target) := rfl

private def alreadyAttached (g : Game) (source : Nat) (target : Tgt) : Bool :=
  (findBf g source).any fun o => match target with
    | .obj id => o.p.attached == some id && o.p.attachedPl.isNone
    | .pl player => o.p.attachedPl == some player && o.p.attached.isNone

private def attachIfNew (source : Nat) (target : Tgt) : EffI :=
  .look (fun g => if alreadyAttached g source target then 0 else 1) fun changed =>
    if changed = 0 then .prims 0 [] else attachTurned source target

private theorem attachIfNew_run (g : Game) (source : Nat) (target : Tgt) :
    (attachIfNew source target).run g =
      if alreadyAttached g source target then g
      else attachStamped g source (stampAuraAttachment g target) := by
  cases done : alreadyAttached g source target <;> simp [attachIfNew, EffI.run, done, runPrims, attachTurned_run]

/-- Use for an effect that turns a permanent face up and permits a legal
attachment for the resulting Aura. With no legal host, only the turn happens. -/
def turnUpAura (source key : Nat) : EffI :=
  .look (fun g => if downNow g source && (findBf g source).any (fun o => !(turnPrintedFace o).nonperm) &&
      !instantOrSorceryComponent g source then
    match auraTurnChoice g source key with
    | some (.obj target) => 2 * target + 2
    | some (.pl player) => 2 * player + 3
    | none => 1
    else 0) fun encoded =>
      if encoded = 0 then turnPermanentUp source
      else if encoded = 1 then turnByEffect source
      else .seq (turnByEffect source) (attachIfNew source (if encoded % 2 == 0 then
        .obj (encoded / 2 - 1) else .pl (encoded / 2 - 1)))

theorem turnUpAura_attaches (g : Game) (source key : Nat) (target : Tgt)
    (down : downNow g source = true) (permanent : (findBf g source).any (fun o => !(turnPrintedFace o).nonperm) = true)
    (components : instantOrSorceryComponent g source = false)
    (chosen : auraTurnChoice g source key = some target) :
    let up := turnUpLogged g source
    (turnUpAura source key).run g =
      if alreadyAttached up source target then up else attachStamped up source (stampAuraAttachment up target) := by
  dsimp only
  cases target with
  | obj id =>
    have parity : (2 * id + 2) % 2 = 0 := by omega
    have positive : 2 * id + 2 ≠ 1 := by omega
    simp [turnUpAura, EffI.run, down, permanent, components, chosen, parity, positive, turnByEffect_run, attachIfNew_run]
  | pl player =>
    have parity : (2 * player + 3) % 2 = 1 := by omega
    have index : (2 * player + 3) / 2 - 1 = player := by omega
    have positive : 2 * player + 3 ≠ 1 := by omega
    simp [turnUpAura, EffI.run, down, permanent, components, chosen, parity, index, positive, turnByEffect_run, attachIfNew_run]

end CR.FaceUpLoop
