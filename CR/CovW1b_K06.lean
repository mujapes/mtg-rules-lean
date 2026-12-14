import CR.CovW1_K11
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

def onBfId (g : Game) (i : Nat) : Nat := if (findBf g i).isSome then 1 else 0

/-- 610.3: exile t until src leaves the battlefield -/
def untilE (src ctl k t : Nat) : EffI :=
  .look (fun g => onBfId g src) fun b =>
    if b = 1 then .bind (.leave t .exile) (fun n => .delay src ctl k ⟨.once, some (n, .exile)⟩ (leavesPat src))
    else .book (fun g => g) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- the object the fired delayed trigger with stack key y refers to (603.7c) -/
def refOf (g : Game) (y : Nat × Nat) : Nat := ((g.drefs.find? (·.1 == y)).map (·.2.1)).getD 0

/-- 610.3: the second one-shot effect: return the referred object to the battlefield -/
def retE (y : Nat × Nat) : EffI := .look (fun g => refOf g y) fun i => .move i .battlefield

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

theorem ret_run (y : Nat × Nat) (g : Game) : (retE y).run g = (EffI.move (refOf g y) .battlefield).run g := rfl

/-! ## 608.2i: look back at an object that has left the battlefield -/

/-- the last known record of object i (Game.lki, newest first) -/
def lkiOf (g : Game) (i : Nat) : Option SB.Perm := g.lki.reverse.find? (·.id == i)

/-- 608.2i: after a permanent leaves the battlefield, an effect can still read its characteristics as it
last existed there (the record written by the mover), though it is no longer in that zone -/
theorem lki_after_leave (g : Game) (t : Nat) (z : Zone) (o : GO) (hf : findBf g t = some o) :
    lkiOf (moveBf g t z) t = some o.p := by
  have hid : o.p.id = t := by have := List.find?_some hf; simp at this; exact this.1
  simp [lkiOf, moveBf, hf, hid]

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

end CR.CovW1b_K06
