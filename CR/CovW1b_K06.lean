import CR.CovW1_K11
import CR.ReplGame
/-!
# W1b K06: "until" zone changes (610.3, 610.3a-c), look-back reads (608.2i), effects tracking an object (608.2j/k, 707.11, 201.5)

`untilE src ctl k t`: if the source is still on the battlefield (610.3a/b: the event "src leaves" has
not happened yet), exile permanent t and create a delayed trigger of src (its k-th triggered ability,
controlled by ctl) that refers to the exiled card (DOpt.ref, 603.7c) and triggers when src leaves the
battlefield; otherwise nothing moves. The delayed trigger's effect (card data at key (src, 2k+2)) is
`retE y`: read the object the fired trigger refers to (Game.drefs, written by the loop's trigC) and move
it to the battlefield. Quantified over every game, source, controller and object; no card names.
-/
namespace CR.CovW1b_K06
open CR CR.Gm CR.GameValid

/-- "src leaves the battlefield" as an event pattern -/
def leavesPat (src : Nat) : Event → Bool
  | .zone i _ z _ => i == src && z == .battlefield
  | _ => false

/-- The spell's new stack object identifies the start of casting, before
its cast-completion event and any later events. -/
def spellEntryCursor (g : Game) (spell : Nat) : Option Nat :=
  g.evs.zipIdx.findSome? fun (event, index) =>
    match event with
    | .zone _ id origin .stack => if id == spell && origin != .stack then some (index + 1) else none
    | _ => none

/-- Execute the initial zone change only if the specified event has not
occurred since the instruction's source was put on the stack or triggered. -/
def exileBeforeEvent (cursor target : Nat) (event : Event → Bool) (record : Nat → EffI) : EffI :=
  .look (fun g => if cursor ≤ g.evs.length && !(g.evs.drop cursor).any event then 1 else 0)
    fun waiting =>
      if waiting = 1 then
        .bind (.leave target .exile) fun exiled =>
          .look (fun g => if (objById g exiled).any (fun o => o.zone == .exile) then 1 else 0)
            fun arrived => if arrived = 1 then record exiled else .prims 0 []
      else .prims 0 []

theorem exileBeforeEvent_event_passed (g : Game) (cursor target : Nat) (event : Event → Bool)
    (record : Nat → EffI) (happened : (g.evs.drop cursor).any event = true) :
    (exileBeforeEvent cursor target event record).run g = g := by
  simp only [exileBeforeEvent, EffI.run, happened, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ite_false, Nat.zero_ne_one, runPrims, List.foldl_nil]

def exileBeforeSpellEvent (spell target : Nat) (event : Event → Bool) (record : Nat → EffI) : EffI :=
  .look (fun g => (spellEntryCursor g spell).getD 0) fun cursor =>
    if cursor = 0 then .prims 0 [] else exileBeforeEvent cursor target event record

theorem exileBeforeSpellEvent_at_cursor (g : Game) (spell target cursor : Nat)
    (event : Event → Bool) (record : Nat → EffI) (found : spellEntryCursor g spell = some (cursor + 1)) :
    (exileBeforeSpellEvent spell target event record).run g =
      (exileBeforeEvent (cursor + 1) target event record).run g := by
  simp [exileBeforeSpellEvent, EffI.run, found]

/-- Exile a permanent until the specified source leaves the battlefield.
The return follows the actual exiled object between resolving instructions. -/
def exileUntilDeparture (cursor source target : Nat) : EffI :=
  exileBeforeEvent cursor target (leavesPat source) fun exiled =>
    if source == target then .move exiled .battlefield
    else ReplGame.registerExileReturn source exiled

/-- Apply a linked return within the same resolving instruction, immediately
after the specified departure. The exile identity is the one captured at entry. -/
def returnExiledOnDeparture (departure : EffI) (source exiled : Nat) : EffI :=
  .look (fun g => g.evs.length) fun cursor =>
    .seq departure (.look (fun g => if (g.evs.drop cursor).any (leavesPat source) &&
        (objById g exiled).any (fun o => o.zone == .exile) then 1 else 0) fun ready =>
      if ready = 1 then .move exiled .battlefield else .prims 0 [])

theorem returnExiledOnDeparture_event (g : Game) (departure : EffI) (source exiled : Nat)
    (happened : (((departure.run g).evs.drop g.evs.length).any (leavesPat source)) = true)
    (present : (objById (departure.run g) exiled).any (fun o => o.zone == .exile) = true) :
    (returnExiledOnDeparture departure source exiled).run g =
      (EffI.move exiled .battlefield).run (departure.run g) := by
  simp only [returnExiledOnDeparture, EffI.run, happened, present, Bool.and_self, ite_true]

def onBfId (g : Game) (i : Nat) : Nat := if (findBf g i).isSome then 1 else 0

/-- 610.3: exile t until src leaves the battlefield -/
def untilE (src ctl k t : Nat) : EffI :=
  .look (fun g => onBfId g src) fun b =>
    if b = 1 then .bind (.leave t .exile) (fun n => .delay src ctl k ⟨.once, some (n, .exile)⟩ (leavesPat src))
    else .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- Resolve a stored reference only while the object still exists in its recorded zone. -/
def currentReturnReference (g : Game) (key : Nat × Nat) (zone : Zone) : Option Nat :=
  (g.drefs.find? (·.1 == key)).bind fun (_, card, expected) =>
    if expected == zone && (objById g card).any (fun o => o.zone == zone) then some card else none

/-- Move the exiled object of this reference back to the battlefield. -/
def retE (y : Nat × Nat) : EffI :=
  .look (fun g => ((currentReturnReference g y .exile).map Nat.succ).getD 0) fun
    | 0 => .prims 0 []
    | id + 1 => .move id .battlefield

/-- 610.3a / 610.3b: if src has already left the battlefield when the effect would exile t, nothing moves -/
theorem until_event_passed (src ctl k t : Nat) (g : Game) (h : findBf g src = none) :
    (untilE src ctl k t).run g = g := by
  simp [untilE, onBfId, h, EffI.run]

/-- SCHEMA 610.3: otherwise t is exiled as a new object and the game holds a new delayed trigger of src,
triggering on src leaving the battlefield, that refers to exactly that exiled card -/
theorem until_exiles (src ctl k t : Nat) (g : Game) (o s : GO) (h : findBf g src = some s) (ht : findBf g t = some o) :
    let g1 := StickerClock.renewMoved g (moveBf g t .exile)
    (untilE src ctl k t).run g = (EffI.delay src ctl k ⟨.once, some (g.fresh, .exile)⟩ (leavesPat src)).run g1 ∧
      (∃ x ∈ g1.objs, x.p.id = g.fresh ∧ x.zone = .exile) ∧
      ((untilE src ctl k t).run g).dnew = g1.dnew ++ [{ ctrl := ctl, src := src, k := k, dur := .once, ref := some (g.fresh, .exile), born := g1.evs.length, pat := leavesPat src, tag := g1.cleanups }] := by
  have hb : onBfId g src = 1 := by simp [onBfId, h]
  refine ⟨?_, ⟨{ o with zone := .exile, cvo := none, rgn := [], p := (leaveP o { o.p with id := g.fresh, attached := none, ctrl := zctl o .exile, ts := g.fresh }).reborn }, by simp [StickerClock.renewMoved, moveBf, ht], by simp, rfl⟩, ?_⟩
  · simp only [untilE, EffI.run, hb, if_true]; rfl
  · simp only [untilE, EffI.run, hb, if_true]; rfl

/-- 610.3 + 610.3c: the second effect moves the referred exiled card to the battlefield, and it comes
back under its OWNER's control (zctl: from exile to the battlefield, the owner) -/
theorem return_owner (o : GO) (h : o.zone = .exile) : zctl o .battlefield = o.owner := by
  simp [zctl, h]

theorem ret_run (y : Nat × Nat) (g : Game) :
    (retE y).run g = match currentReturnReference g y .exile with
      | none => g
      | some id => (EffI.move id .battlefield).run g := by
  cases ref : currentReturnReference g y .exile <;> simp [retE, ref, EffI.run, runPrims]

theorem ret_missing (y : Nat × Nat) (g : Game) (missing : g.drefs = []) :
    (retE y).run g = g := by
  simp [ret_run, currentReturnReference, missing]

/-! ## 608.2i: look back at an object that has left the battlefield -/

/-- the last known record of object i (Game.lki, newest first) -/
def lkiOf (g : Game) (i : Nat) : Option SB.Perm := g.lki.reverse.find? (·.id == i)

/-- 608.2i: after a permanent leaves the battlefield, an effect can still read its characteristics as it
last existed there (the record written by the mover), though it is no longer in that zone -/
theorem lki_after_leave (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    lkiOf (moveBf g t z) t = some (lastKnownPerm g o) := by
  have hid : o.p.id = t := by have := List.find?_some hf; simp at this; exact this.1
  simp [lkiOf, moveBf, hf, hid, lastKnownPerm]

/-! ## 608.2k / 707.11 / 201.5: an effect tracks its object by identity -/

/-- 608.2k, 707.11, 201.5: an effect refers to an object by its id; changing the object's
characteristics (here: it becomes a copy of something else, changing its name) does not change which
object that is: the battlefield lookup by the same id finds the changed object -/
theorem tracks_through_copy (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (i : Nat) (o : GO)
    (hf : findBf g i = some o) :
    ∃ x, findBf ((CovW1_K11.copyE t src exc).run g) i = some x ∧ x.p.id = o.p.id ∧ x.zone = o.zone := by
  have hk := CovW1_K11.cpH_kept t src exc g
  show ∃ x, (g.objs.map (CovW1_K11.cpH t src exc g)).find? _ = some x ∧ _
  rw [List.find?_map]
  have : (g.objs.find? ((fun o => o.p.id == i && onBf o) ∘ CovW1_K11.cpH t src exc g)) = some o := by
    have e : ((fun o => o.p.id == i && onBf o) ∘ CovW1_K11.cpH t src exc g) = (fun o => o.p.id == i && onBf o) := by
      funext x; simp [Function.comp, onBf, (hk x).1, (hk x).2.1]
    rw [e]; exact hf
  rw [this]; exact ⟨_, rfl, (hk o).1, (hk o).2.1⟩

/-- 608.2j: a check of one characteristic reads only that characteristic: the quality "card type c"
gives the same answer for any two records with the same card-type data -/
theorem quality_reads_only (g : Game) (c : Nat) (s s' : SB.Perm)
    (h : s.hasType c = s'.hasType c) : Qual.hits g (8 * c + 1) s = Qual.hits g (8 * c + 1) s' := by
  have h1 : (8 * c + 1) % 8 = 1 := by omega
  have h2 : (8 * c + 1) / 8 = c := by omega
  simp only [Qual.hits, h1, h2, h]

#guard
  let permanent (id : Nat) : SB.Perm :=
    { id := id, ctrl := 1, name := id, tough := 2, damage := 0, dt := false, legend := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .battlefield, p := permanent 1 },
      { zone := .battlefield, p := permanent 2 }], pls := [player, player], fresh := 5,
      evs := [.zone 3 4 .hand .stack] }
  let instruction := exileBeforeSpellEvent 4 2 (leavesPat 1) fun exiled =>
    returnExiledOnDeparture (.leave 1 .graveyard) 1 exiled
  let after := (ReplGame.replT instruction).run g
  let later := { g with evs := g.evs ++ [.zone 1 8 .battlefield .graveyard] }
  let skipped := (ReplGame.replT instruction).run later
  (objById after 6).any (fun o => o.zone == .graveyard) &&
    (objById after 7).any (fun o => o.zone == .battlefield && o.p.ctrl == o.owner) &&
    (objById skipped 2).any (fun o => o.zone == .battlefield) && after.dnew.isEmpty

#guard
  let permanent (id : Nat) : SB.Perm :=
    { id := id, ctrl := 1, name := id, tough := 2, damage := 0, dt := false, legend := false }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .battlefield, p := permanent 1 },
      { zone := .battlefield, p := permanent 2 }], pls := [player, player], fresh := 5 }
  let exiled := (ReplGame.replT (exileUntilDeparture 0 1 2)).run g
  let unchanged := (ReplGame.replT (.tap 1 true)).run exiled
  let departed := (ReplGame.replT (.destroy 1)).run unchanged
  let expired := (ReplGame.replT (.move 5 .hand)).run exiled
  let withoutReturn := (ReplGame.replT (.leave 1 .graveyard)).run expired
  (objById unchanged 5).any (fun o => o.zone == .exile) &&
    (objById departed 7).any (fun o => o.zone == .battlefield && o.p.ctrl == o.owner) &&
    departed.dnew.isEmpty && (departed.ext ReplGame.exileReturnLinkTag).isEmpty &&
    (objById withoutReturn 6).any (fun o => o.zone == .hand) &&
    (objById withoutReturn 8).isNone && (withoutReturn.ext ReplGame.exileReturnLinkTag).isEmpty

end CR.CovW1b_K06
