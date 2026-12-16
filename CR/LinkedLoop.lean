import CR.GameValidP3
import CR.ReplGame
/-!
# 607 linked abilities on the real Game (GAPS 306, R13)

R13 puts the ledger of CR.Linked into the `Game` (`Game.links : Linked.Ledger`). The first ability of
a pair writes it with `record` (a bookkeeping effect, `EffI.book`), the second reads it through
the general reading constructor `EffI.look`; so every theorem of CR.Linked (607.1 only the first
ability's own records, 607.3 each exiled card, 607.4/607.5 pairs apart, 607.5a undefined = nothing)
is now a statement about the ledger the game loop keeps.
* 400.7: records are keyed by object id; an object that changes zones is a new object with a new
  id (GameMove gives it `fresh`), so the new object's pairs start empty (`fresh_no_links`, under the
  invariant that no record names an id not yet issued).
-/
namespace CR.LinkedLoop
open CR CR.Gm CR.GameValid

/-- 607.2: the first ability of pair p of object o did v (exiled card v, made object v, chose v) -/
def record (o : Nat) (p : Linked.Pair) (v : Nat) : EffI :=
  .book (fun g => { g with links := Linked.record g.links o p v }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- what the second ability of pair p of object o may refer to now -/
def refsG (o : Nat) (p : Linked.Pair) (g : Game) : List Nat := Linked.refs g.links o p

/-- 607.3: the second ability does k to EACH thing the first recorded (oldest first) -/
def eachRef (o : Nat) (p : Linked.Pair) (k : Nat → EffI) : EffI :=
  .look (fun g => (refsG o p g).length) (fun n =>
    (List.range n).foldr (fun i e => .seq (.look (fun g => (refsG o p g).getD i 0) k) e) (.prims 0 []))

/-- 607.2d/f: the second ability uses the value chosen (the latest one); undefined = does nothing (607.5a) -/
def useChosen (o : Nat) (p : Linked.Pair) (k : Nat → EffI) : EffI :=
  .look (fun g => (refsG o p g).length) (fun n => if n = 0 then .prims 0 [] else
    .look (fun g => ((refsG o p g).getLast?).getD 0) k)

/-- 607.2e: read a piece of information once, during the first linked
ability's resolution, and record it for its partner. -/
def note (o : Nat) (p : Linked.Pair) (read : Game → Nat) : EffI :=
  .look read (record o p)

/-- 607.2f: choose from at least two identified words and store the chosen
word's identifier under this printed pair. The choice index is private
to this instruction and is not what the linked ability reads. -/
def chooseWord (o slot player key first second : Nat) (rest : List Nat := []) : EffI :=
  let words := first :: second :: rest
  .choose player key false 0 words.length (fun _ _ => true) fun index =>
    record o (.printed slot) (words.getD index first)

/-- 607.2m: when an effect puts a permanent onto the battlefield
with an anchor choice, record the choice on its new identity. A move
that is prevented or sent elsewhere creates no anchor choice. -/
def chooseAnchorEntry (source slot key first second : Nat) : EffI :=
  .bind (ReplGame.replT (.move source .battlefield)) fun permanent =>
    .look (fun g => ((findBf g permanent).map (fun o => o.p.ctrl + 1)).getD 0) fun
    | 0 => .prims 0 []
    | controller + 1 => chooseWord permanent slot controller key first second

def anchorChosen (g : Game) (o slot word : Nat) : Bool :=
  Linked.chosen g.links o (.printed slot) == some word

/-- The configured activation slot functions only with its linked
anchor choice. All other slot numbers keep their original meaning. -/
def withAnchorActivations (R : Rules) (anchor : Nat → Nat → Option (Nat × Nat)) : Rules :=
  { R with actWhen := fun o index pos g =>
      R.actWhen o index pos g && (anchor (l1 g o.p).name index).all fun (slot, word) =>
        anchorChosen g o.p.id slot word }

theorem anchor_activation_needs_word (R : Rules) (anchor) (g : Game) (o : GO)
    (index slot word : Nat) (pos : TurnPos)
    (registered : anchor (l1 g o.p).name index = some (slot, word))
    (unselected : anchorChosen g o.p.id slot word = false) :
    (withAnchorActivations R anchor).actWhen o index pos g = false := by
  simp [withAnchorActivations, registered, unselected]

private def anchorEntryExample : Game :=
  let card : SB.Perm :=
    { id := 0, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .hand, p := card }], pls := [player], fresh := 1, picks := fun _ => 1 }

theorem effect_entry_records_anchor :
    let after := (chooseAnchorEntry 0 3 0 77 99).run anchorEntryExample
    anchorChosen after 1 3 99 = true ∧ anchorChosen after 1 3 77 = false ∧
      anchorChosen after 0 3 99 = false := by
  decide

example :
    let blocked := { anchorEntryExample with ext := fun tag =>
      if tag = ReplGame.rTag then
        [[-1, 0, 6, 0, ReplGame.zc .hand, ReplGame.zc .battlefield, 11, 0, 0, -1, 0]]
      else [] }
    let after := (chooseAnchorEntry 0 3 0 77 99).run blocked
    anchorChosen after 1 3 99 = false ∧ (findBf after 1).isNone = true := by
  decide

/-- 607.5: the two abilities installed by one effect share a captured
grant identity. Different grant effects reserve different identities. -/
def withNewLinkedPair (slot : Nat) (install : Linked.Pair → EffI) : EffI :=
  .look Game.fresh fun grant =>
    .seq (.book (fun g => { g with fresh := g.fresh + 1 })
      (fun _ => ⟨rfl, Nat.le_succ _, rfl, rfl, rfl⟩)) (install (.granted grant slot))

theorem withNewLinkedPair_run (slot : Nat) (install : Linked.Pair → EffI) (g : Game) :
    (withNewLinkedPair slot install).run g =
      (install (.granted g.fresh slot)).run { g with fresh := g.fresh + 1 } := rfl

/-- Consecutive grants of the same slot keep both records on the same
object without letting either grant consume the other's value. -/
theorem successiveGrants_apart (g : Game) (object slot first second : Nat) :
    let linked := (withNewLinkedPair slot (fun p => record object p first)).run g
    let result := (withNewLinkedPair slot (fun p => record object p second)).run linked
    refsG object (.granted g.fresh slot) result = refsG object (.granted g.fresh slot) g ++ [first] ∧
      refsG object (.granted (g.fresh + 1) slot) result =
        refsG object (.granted (g.fresh + 1) slot) g ++ [second] ∧
      refsG object (.printed slot) result = refsG object (.printed slot) g := by
  simp [withNewLinkedPair_run, refsG, record, EffI.run, Linked.refs, Linked.record, List.filter_append]

/-! ## Theorems -/

theorem record_run (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) :
    ((record o p v).run g).links = Linked.record g.links o p v ∧ ((record o p v).run g).objs = g.objs := ⟨rfl, rfl⟩

/-- 607.1: after the first ability records v, the second refers to v (after the earlier records) -/
theorem refers_after_record (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) :
    refsG o p ((record o p v).run g) = refsG o p g ++ [v] := Linked.refs_record _ _ _ _

/-- 607.1/607.4: a record of another pair of the same object is not seen -/
theorem other_pair_unseen (o : Nat) (p q : Linked.Pair) (v : Nat) (h : q ≠ p) (g : Game) :
    refsG o q ((record o p v).run g) = refsG o q g := Linked.other_ability g.links o q p v (Ne.symm h)

/-- 607.1: a record of another object is not seen -/
theorem other_object_unseen (o o' : Nat) (p q : Linked.Pair) (v : Nat) (h : o' ≠ o) (g : Game) :
    refsG o' q ((record o p v).run g) = refsG o' q g := Linked.other_object g.links o' o q p v (Ne.symm h)

/-- 607.5a: a chosen value that was never recorded: the second ability does nothing -/
theorem undefined_nothing (o : Nat) (p : Linked.Pair) (k : Nat → EffI) (g : Game) (h : refsG o p g = []) :
    (useChosen o p k).run g = g := by
  simp [useChosen, EffI.run, h, runPrims]

/-- 607.2d: a recorded choice: the second ability runs with the latest value -/
theorem uses_latest (o : Nat) (p : Linked.Pair) (v : Nat) (k : Nat → EffI) (g : Game) :
    (useChosen o p k).run ((record o p v).run g) = (k v).run ((record o p v).run g) := by
  simp [useChosen, EffI.run, refers_after_record]

theorem uses_note (o : Nat) (p : Linked.Pair) (read : Game → Nat) (use : Nat → EffI) (g : Game) :
    (useChosen o p use).run ((note o p read).run g) =
      (use (read g)).run ((note o p read).run g) :=
  uses_latest o p (read g) use g

theorem uses_word (o slot player key first second : Nat) (rest : List Nat) (use : Nat → EffI)
    (g : Game) (chosen : g.picks (player, key) < (first :: second :: rest).length) :
    let after := (chooseWord o slot player key first second rest).run g
    (useChosen o (.printed slot) use).run after =
      (use ((first :: second :: rest).getD (g.picks (player, key)) first)).run after := by
  simpa only [chooseWord, EffI.run, pickC, chosen, decide_true, Bool.true_and,
    Bool.false_or, ite_true] using
    uses_latest o (.printed slot) ((first :: second :: rest).getD (g.picks (player, key)) first) use g

/-- 607.3 with nothing recorded: "each exiled card" is no card: nothing happens -/
theorem each_none (o : Nat) (p : Linked.Pair) (k : Nat → EffI) (g : Game) (h : refsG o p g = []) :
    (eachRef o p k).run g = g := by
  simp [eachRef, EffI.run, h, runPrims]

/-- the ledger is bookkeeping: recording keeps every game valid (it is an effect of the language) -/
theorem record_valid (o : Nat) (p : Linked.Pair) (v : Nat) (g : Game) (h : Valid12 g) :
    Valid12 ((record o p v).run g) := EffI.valid _ g h

/-- 400.7: an object id never issued has no records, so the new object a zone change creates
(id = fresh) starts with every pair empty -/
theorem fresh_no_links (g : Game) (hl : ∀ r ∈ g.links, r.obj < g.fresh) (p : Linked.Pair) :
    refsG g.fresh p g = [] := by
  unfold refsG Linked.refs; simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro r hr; have := hl r hr; simp; omega

end CR.LinkedLoop
