import CR.ReplGame
/-!
# Core item 2, round 6 step 2: a spell leaving the stack is an event of the one step (614.6, 614.12, 616.1b)

A resolving spell (608.2n, 608.3) or a countered one (701.6a) moves from the stack: event
`.move t .stack z {}` offered to `ReplGame.replG` on the game's rows. The outcome:
* a move to another zone z' (614.6: "instead put it into ..."), except the stack / outside the game, which a
  spell leaving the stack cannot be sent to by a replacement (it would not leave; OWN CALL, HOLES R6);
* the entry modifications of a permanent spell entering (614.1c/614.12: tapped, +1/+1 counters 122.6;
  616.1b: under a player's control, as a layer-2 row of the layer store, like the effect step's entE);
* a prohibition on the battlefield move sends the spell to its owner's graveyard (608.3e).
  Replacements for that new move are checked after writing back the first move's rows;
* for other canceled or non-move results, the spell leaves to the original destination.
The rows that applied write back (one-shot rows go, ReplGame.wbG).
-/
namespace CR.ReplStack
open CR CR.Gm CR.GameValid CR.ReplOne CR.ReplGame

def okZ (z : Zone) : Bool := !(z == .stack || z == .outside)

/-- the spell object is on the stack (only then is there a move to replace) -/
def onSt (g : Game) (t : Nat) : Bool := g.objs.any (fun o => o.p.id == t && o.zone == .stack)

/-- 701.27j/701.28h: the represented back face of a front-up
double-faced spell can be an instant or sorcery. A spell copy carries
the layout and alternative face data of the object copied. -/
def hasNonpermanentBack (g : Game) (spell : Nat) : Bool :=
  (g.objs.find? (fun o => o.p.id == spell && o.zone == .stack)).any fun o =>
    (o.lay == Lay.tdfc || o.lay == Lay.mdfc) && !downNow g spell &&
      !(g.tback.any (·.1 == spell)) && o.alt.head?.any (·.nonperm)

def enterBackResult (g : Game) (spell : Nat) (zone : Zone) (entry : EntM) : Zone × EntM :=
  if zone == .battlefield && entry.back && hasNonpermanentBack g spell then (.graveyard, {})
  else (zone, entry)

theorem enterBackResult_spell (g : Game) (spell : Nat) (entry : EntM)
    (back : entry.back = true) (nonpermanent : hasNonpermanentBack g spell = true) :
    enterBackResult g spell .battlefield entry = (.graveyard, {}) := by
  simp [enterBackResult, back, nonpermanent]

theorem enterBackResult_ok (g : Game) (spell : Nat) (zone : Zone) (entry : EntM)
    (ok : okZ zone = true) :
    okZ (enterBackResult g spell zone entry).1 = true := by
  unfold enterBackResult
  split
  · rfl
  · exact ok

private def writeMoveRows (g : Game) (spell : Nat) (zone : Zone) : Game :=
  ReplGame.wbG (traceG g (.move spell .stack zone {})) g

/-- An applicable prohibition on the battlefield move invokes 608.3e. -/
def battlefieldEntryProhibited (g : Game) (spell : Nat) (zone : Zone) : Bool :=
  zone == .battlefield && costProhibited g (.move spell .stack zone {})

private def moveDestination (g : Game) (spell : Nat) (zone : Zone) : Zone × EntM :=
  match replG g (.move spell .stack zone {}) with
  | some (.move _ _ result entry) =>
    if okZ result then enterBackResult g spell result entry else (zone, {})
  | _ => (zone, {})

/-- The final destination and any modifications for a spell leaving the stack. -/
def outZ (g : Game) (t : Nat) (z : Zone) : Zone × EntM :=
  if onSt g t then
    if battlefieldEntryProhibited g t z then moveDestination (writeMoveRows g t z) t .graveyard
    else moveDestination g t z
  else (z, {})

/-- Consume the rows used by the proposed move and, if applicable, its
separate fallback move to the graveyard. -/
def outG (g : Game) (t : Nat) (z : Zone) : Game :=
  { g with ext :=
    if onSt g t then
      let next := writeMoveRows g t z
      if battlefieldEntryProhibited g t z then (writeMoveRows next t .graveyard).ext else next.ext
    else g.ext }

private theorem writeMoveRows_other_tag (g : Game) (spell : Nat) (zone : Zone) (tag : Nat)
    (other : tag ≠ rTag) : (writeMoveRows g spell zone).ext tag = g.ext tag := by
  unfold writeMoveRows ReplGame.wbG
  split
  · rfl
  · simp [other]

theorem outG_other_tag (g : Game) (spell : Nat) (zone : Zone) (tag : Nat)
    (other : tag ≠ rTag) : (outG g spell zone).ext tag = g.ext tag := by
  simp only [outG]
  split
  · split <;> simp [writeMoveRows_other_tag, other]
  · rfl

theorem prohibited_entry_destination (g : Game) (spell : Nat)
    (present : onSt g spell = true)
    (denied : costProhibited g (.move spell .stack .battlefield {}) = true)
    (noGraveyardReplacement : replG (writeMoveRows g spell .battlefield)
      (.move spell .stack .graveyard {}) = some (.move spell .stack .graveyard {})) :
    outZ g spell .battlefield = (.graveyard, {}) := by
  simp [outZ, present, battlefieldEntryProhibited, denied, moveDestination,
    noGraveyardReplacement, okZ, enterBackResult]

/-- 614.1c / 614.12: the entry modifications reach the entering permanent through the game's own entry
machinery (the entry record, ext 91, read by Game.entT / entP1 in entO as the spell enters): for the
duration of the move only -/
def hookG (g : Game) (t : Nat) (m : EntM) : Game :=
  { g with ext := fun k => if k = 91 && (m.tap || m.p1 != 0 || m.cp != 0 || m.back) then g.ext 91 ++ [[(t : Int), if m.tap then 1 else 0, (m.p1 : Int), (m.cp : Int), if m.back then 1 else 0]] else g.ext k }

/-- after the move: the entry record is the game's again; 616.1b "enters under player pl's control" is a
layer-2 row of the layer store for the new object `n` (like the effect step's entE / ctlRow) -/
def fin (g0 : Game) (m : EntM) (g : Game) : Game :=
  if 0 < m.ctl then { g with ext := fun k => if k = 91 then g0.ext 91 else (ctlRow g0.fresh (m.ctl - 1) g).ext k }
  else { g with ext := fun k => if k = 91 then g0.ext 91 else g.ext k }

/-- fin changes only the extension store -/
theorem fin_eq (g0 : Game) (m : EntM) (g : Game) : ∃ e, fin g0 m g = { g with ext := e } := by
  unfold fin; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private def stackJunkyardCard (before : Game) (spell : Nat) (destination : Zone) : Option Nat :=
  if battlefieldEntryProhibited before spell destination then
    attractionJunkyardMove (writeMoveRows before spell destination) (.move spell .stack .graveyard {})
  else attractionJunkyardMove before (.move spell .stack destination {})

/-- Complete a stack move and record a junkyard arrival only if the
intrinsic Attraction rule supplied the successful command destination. -/
def finishLeave (before : Game) (spell : Nat) (destination : Zone) (m : EntM) (after : Game) : Game :=
  let moved := fin before m after
  match stackJunkyardCard before spell destination with
  | some card => markJunkyardArrival card before.evs.length moved
  | none => moved

theorem finishLeave_extOnly (before : Game) (spell : Nat) (destination : Zone) (m : EntM)
    (after : Game) : ∃ ext, finishLeave before spell destination m after = { after with ext } ∧
      ∀ tag ≠ attractionJunkyardTag, ext tag = (fin before m after).ext tag := by
  obtain ⟨base, shape⟩ := fin_eq before m after
  cases found : stackJunkyardCard before spell destination with
  | none => exact ⟨base, by simpa [finishLeave, found] using shape, fun tag _ => by rw [shape]⟩
  | some card =>
    obtain ⟨ext, changed, preserved⟩ :=
      markJunkyardArrival_extOnly card before.evs.length (fin before m after)
    refine ⟨ext, ?_, preserved⟩
    simp only [finishLeave, found]
    rw [changed, shape]

@[simp] theorem finishLeave_ctleffs (before : Game) (spell : Nat) (destination : Zone)
    (m : EntM) (after : Game) :
    (finishLeave before spell destination m after).ctleffs = after.ctleffs := by
  obtain ⟨_, shape, _⟩ := finishLeave_extOnly before spell destination m after
  rw [shape]

@[simp] theorem finishLeave_outside (before : Game) (spell : Nat) (destination : Zone)
    (m : EntM) (after : Game) :
    (finishLeave before spell destination m after).outside = after.outside := by
  obtain ⟨_, shape, _⟩ := finishLeave_extOnly before spell destination m after
  rw [shape]

@[simp] theorem finishLeave_fcast (before : Game) (spell : Nat) (destination : Zone)
    (m : EntM) (after : Game) :
    (finishLeave before spell destination m after).fcast = after.fcast := by
  obtain ⟨_, shape, _⟩ := finishLeave_extOnly before spell destination m after
  rw [shape]

theorem finishLeave_idle (before : Game) (spell : Nat) (destination : Zone) (m : EntM)
    (after : Game) (idle : traceG before (.move spell .stack destination {}) = []) :
    finishLeave before spell destination m after = fin before m after := by
  have allowed : costProhibited before (.move spell .stack destination {}) = false := by
    unfold costProhibited costEvent
    rw [idle]
    cases replG before (.move spell .stack destination {}) <;> rfl
  simp [finishLeave, stackJunkyardCard, attractionJunkyardMove, idle, battlefieldEntryProhibited, allowed]

theorem finishLeave_no_move (before : Game) (spell : Nat) (destination : Zone) (m : EntM)
    (after : Game) (noMove : after.evs = before.evs) :
    finishLeave before spell destination m after = fin before m after := by
  have log : (fin before m after).evs = before.evs := by unfold fin; split <;> exact noMove
  cases found : stackJunkyardCard before spell destination <;>
    simp [finishLeave, found, markJunkyardArrival, log]

@[simp] theorem hookG_nil (g : Game) (t : Nat) : hookG g t {} = g := by
  unfold hookG; cases g; simp only [Game.mk.injEq, true_and, and_true]; funext k; simp

/-- no entry modification and the entry record untouched by the move: fin changes nothing -/
theorem fin_nil (g0 g : Game) (h : g.ext 91 = g0.ext 91) : fin g0 {} g = g := by
  unfold fin; simp only [Nat.lt_irrefl, ite_false]; cases g; simp only [Game.mk.injEq, true_and, and_true]; funext k; split <;> simp_all

/-- R9: the entry record after hookG: o (the object moving, id t) enters tapped when the step says so -/
theorem hookG_entT (g : Game) (t : Nat) (m : EntM) (o : GO) (ho : o.p.id = t) (hm : m.tap = true) :
    (hookG g t m).entT o = true := by
  simp [hookG, Game.entT, hm, ho]

/-- R9 (616.1c): with no copy row for o in the record before, the record after hookG says: copy of m.cp - 1 -/
theorem hookG_entCp (g : Game) (t : Nat) (m : EntM) (o : GO) (ho : o.p.id = t) (hc : 0 < m.cp)
    (h0 : (g.ext 91).find? (fun r => r.head? == some ((o.p.id : Nat) : Int) && r.getD 3 0 != 0) = none) :
    (hookG g t m).entCp o = m.cp := by
  have hcp : (m.cp != 0) = true := by simp; omega
  have hcp2 : ¬ m.cp = 0 := by omega
  subst ho; simp only [List.getD_eq_getElem?_getD] at h0; simp [hookG, Game.entCp, hcp2, List.find?_append, h0]

/-- R9 (616.1d): back face up when the step said so -/
theorem hookG_entBk (g : Game) (t : Nat) (m : EntM) (o : GO) (ho : o.p.id = t) (hb : m.back = true) :
    (hookG g t m).entBk o = true := by
  simp [hookG, Game.entBk, hb, ho]

/-- R9: and with the step's +1/+1 counters on top of the record's -/
theorem hookG_entP1 (g : Game) (t : Nat) (m : EntM) (o : GO) (ho : o.p.id = t) :
    (hookG g t m).entP1 o = g.entP1 o + m.p1 := by
  have blood : bloodthirstCounters (hookG g t m) o = bloodthirstCounters g o := rfl
  have colors : (hookG g t m).ext castColorTag = g.ext castColorTag := by
    simp [hookG, castColorTag]
  have sun : sunburstAmount (hookG g t m).ext o = sunburstAmount g.ext o := by
    simp only [sunburstAmount, castColorReceipt, colors]
  simp only [Game.entP1, blood, sun]
  by_cases h : (m.tap || m.p1 != 0 || m.cp != 0 || m.back) = true
  · simp [hookG, h, ho, List.filter_append, List.foldl_append] <;> omega
  · have hp : m.p1 = 0 := by simp at h; omega
    have same : (hookG g t m).ext 91 = g.ext 91 := by
      change (if (m.tap || m.p1 != 0 || m.cp != 0 || m.back) = true then _ else _) = _
      rw [if_neg h]
    rw [same, hp, Nat.add_zero]

theorem okZ_ne (z : Zone) (h : okZ z = true) : z ≠ .stack ∧ z ≠ .outside := by
  cases z <;> simp_all [okZ]

private theorem moveDestination_ok (g : Game) (spell : Nat) (zone : Zone)
    (hz : zone ≠ .stack) (ho : zone ≠ .outside) :
    (moveDestination g spell zone).1 ≠ .stack ∧ (moveDestination g spell zone).1 ≠ .outside := by
  unfold moveDestination; split
  · split
    · rename_i h; exact okZ_ne _ (enterBackResult_ok _ _ _ _ h)
    · exact ⟨hz, ho⟩
  · exact ⟨hz, ho⟩

private theorem moveDestination_ne_stack (g : Game) (spell : Nat) (zone : Zone)
    (hz : zone ≠ .stack) : (moveDestination g spell zone).1 ≠ .stack := by
  unfold moveDestination; split
  · split
    · rename_i h; exact (okZ_ne _ (enterBackResult_ok _ _ _ _ h)).1
    · exact hz
  · exact hz

theorem outZ_ok (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) (ho : z ≠ .outside) :
    (outZ g t z).1 ≠ .stack ∧ (outZ g t z).1 ≠ .outside := by
  unfold outZ; split
  · split
    · exact moveDestination_ok _ _ _ (by decide) (by decide)
    · exact moveDestination_ok _ _ _ hz ho
  · exact ⟨hz, ho⟩

theorem outZ_ne_stack (g : Game) (t : Nat) (z : Zone) (hz : z ≠ .stack) : (outZ g t z).1 ≠ .stack := by
  unfold outZ; split
  · split
    · exact moveDestination_ne_stack _ _ _ (by decide)
    · exact moveDestination_ne_stack _ _ _ hz
  · exact hz

theorem outZ_moved (g : Game) (spell : Nat) (zone result : Zone) (entry : EntM)
    (present : onSt g spell = true)
    (rewritten : replG g (.move spell .stack zone {}) = some (.move spell .stack result entry))
    (ok : okZ result = true) :
    outZ g spell zone = enterBackResult g spell result entry := by
  simp [outZ, present, battlefieldEntryProhibited, costProhibited, costEvent, rewritten,
    moveDestination, ok]

/-- No row applies to the move, so the spell moves as proposed. -/
theorem outZ_none (g : Game) (t : Nat) (z : Zone)
    (h : ∀ r ∈ rows g, r.applies (.move t .stack z {}) = false)
    (intrinsic : attractionInactive g (.move t .stack z {}) = true) :
    outZ g t z = (z, {}) ∧ outG g t z = g := by
  obtain ⟨hr, trace⟩ := idleReplacements g (.move t .stack z {}) h intrinsic
  have allowed : battlefieldEntryProhibited g t z = false := by
    simp [battlefieldEntryProhibited, costProhibited, costEvent, hr]
  refine ⟨?_, ?_⟩
  · simp only [outZ, allowed, Bool.false_eq_true, ite_false]
    split
    · unfold moveDestination
      rw [hr]
      simp only
      split <;> simp [enterBackResult]
    · rfl
  · simp only [outG, allowed, Bool.false_eq_true, ite_false]
    split
    · simp [writeMoveRows, ReplGame.wbG, trace]
    · rfl

/-- no spell object under t on the stack: no event, nothing changes -/
theorem out_absent (g : Game) (t : Nat) (z : Zone) (h : onSt g t = false) : outZ g t z = (z, {}) ∧ outG g t z = g := by
  unfold outZ outG; rw [h]; exact ⟨rfl, rfl⟩

end CR.ReplStack
