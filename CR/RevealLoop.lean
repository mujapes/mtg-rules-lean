import CR.ExtStore
import CR.FaceDown
/-!
# 708.9 revealing face-down objects that leave (item 0 step 3, GAPS 315 rest) — a LEAF module

Built only on the extension points (CR/ExtStore): a new record (Game.ext tag 1, rows [old id, owner])
and a new effect (`EffI.gen`), with no edit of any existing module. The loop invariants for the
effect are the ones proved once for all generic effects.

* 708.9: a face-down permanent leaving the battlefield for any other zone, or a face-down spell
  leaving the stack for a zone other than the battlefield, is revealed by its owner to all players.
  `leftDown g`: the zone events in the game's log whose old object is face down (Game.down) and
  that are such a move. `revealE` reveals all of them: one record row and one `Event.ext 1`
  event per object not yet revealed.

Theorems: revealE_records (every face-down object that left is recorded as revealed after the
effect), revealE_objs (nothing in the game's objects changes: revealing is knowledge only),
revealE_event (the reveal is an event of the log), revealE_book (bookkeeping only, so every loop
invariant holds). Residual: the loop does not call revealE by itself at the zone change (the
zone-change path is core); a rules record can attach it to the leaving event's trigger or effect.
-/
namespace CR.RevealLoop
open CR CR.Gm CR.GameValid CR.Ext

/-- the extension tag of this feature (registry in CR/ExtStore) -/
def revTag : Nat := 1

/-- 708.9: does this zone event move a face-down object (Game.down) out in the way 708.9 names? -/
def leaves (g : Game) : Event → Option Nat
  | .zone old _ frm to =>
    if (downOf g old).isSome && ((frm == .battlefield && to != .battlefield) || (frm == .stack && to != .battlefield))
    then some old else none
  | _ => none

/-- the face-down objects whose leaving is in the log -/
def leftDown (g : Game) : List Nat := g.evs.filterMap (leaves g)

/-- revealed ids (first entry of each row) -/
def revealed (g : Game) : List Int := (get g revTag).filterMap (·.head?)

/-- reveal one object: record [id, owner] and log the event -/
def revealOne (g : Game) (i : Nat) : Game :=
  if revealed g |>.contains (i : Int) then g
  else emit (put g revTag [(i : Int), ((g.objs.find? (·.p.id == i)).map (fun o => (o.owner : Int))).getD (-1)]) revTag [(i : Int)]

/-- 708.9: reveal every face-down object that left -/
def revealAll (g : Game) : Game := (leftDown g).foldl revealOne g

theorem revealOne_book : ∀ (g : Game) (i : Nat), (revealOne g i).objs = g.objs ∧ (revealOne g i).fresh = g.fresh ∧
    (revealOne g i).pls = g.pls ∧ (revealOne g i).outside = g.outside ∧ ((revealOne g i).ctleffs, (revealOne g i).team, (revealOne g i).tshare, (revealOne g i).emp) = (g.ctleffs, g.team, g.tshare, g.emp) ∧
    (revealOne g i).evs.length ≥ g.evs.length ∧ (revealOne g i).down = g.down := by
  intro g i; unfold revealOne; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl⟩
  · simp [Ext.emit, Ext.put]

theorem foldl_book : ∀ (l : List Nat) (g : Game), (l.foldl revealOne g).objs = g.objs ∧ (l.foldl revealOne g).fresh = g.fresh ∧
    (l.foldl revealOne g).pls = g.pls ∧ (l.foldl revealOne g).outside = g.outside ∧ ((l.foldl revealOne g).ctleffs, (l.foldl revealOne g).team, (l.foldl revealOne g).tshare, (l.foldl revealOne g).emp) = (g.ctleffs, g.team, g.tshare, g.emp) ∧
    (l.foldl revealOne g).down = g.down
  | [], _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | i :: l, g => by
    have a := revealOne_book g i; have b := foldl_book l (revealOne g i)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
      b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2.2⟩

/-- THEOREM: revealing is bookkeeping only (no object, player, id counter or control record changes) -/
theorem revealAll_book : BookOnly revealAll := fun g =>
  have b := foldl_book (leftDown g) g; ⟨b.1, Nat.le_of_eq b.2.1.symm, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1⟩

/-- 708.9 as an effect of the loop: a generic effect (no object changes, bookkeeping revealAll) -/
def revealE : EffI := .gen (fun _ o => o) revealAll (fun _ => kept_id) revealAll_book

/-- THEOREM (708.9 knowledge only): the effect changes no object -/
theorem revealE_objs (g : Game) : (revealE.run g).objs = g.objs := by
  show g.objs.map (fun o => o) = g.objs; simp

/-- once revealed, revealed for good (records only grow) -/
theorem revealed_mono (g : Game) (i : Nat) : ∀ x ∈ revealed g, x ∈ revealed (revealOne g i) := by
  intro x hx; unfold revealOne; split
  · exact hx
  · simp only [revealed, Ext.get, Ext.emit, Ext.put, ite_true, List.filterMap_append, List.mem_append]; exact Or.inl hx

theorem revealOne_has (g : Game) (i : Nat) : (i : Int) ∈ revealed (revealOne g i) := by
  unfold revealOne; split
  · rename_i h; exact List.contains_iff_mem.mp h
  · simp [revealed, Ext.get, Ext.emit, Ext.put]

theorem foldl_mono : ∀ (l : List Nat) (g : Game), ∀ x ∈ revealed g, x ∈ revealed (l.foldl revealOne g)
  | [], _, _, hx => hx
  | i :: l, g, x, hx => foldl_mono l _ x (revealed_mono g i x hx)

theorem foldl_has : ∀ (l : List Nat) (g : Game), ∀ i ∈ l, (i : Int) ∈ revealed (l.foldl revealOne g)
  | [], _, _, h => absurd h (List.not_mem_nil)
  | j :: l, g, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact foldl_mono l _ _ (revealOne_has g i)
    · exact foldl_has l _ i h

/-- THEOREM (708.9): after the reveal effect, every face-down permanent that left the battlefield for
another zone, and every face-down spell that left the stack for a zone other than the battlefield
(per the game's event log), is revealed to all players -/
theorem revealE_records (g : Game) (old new : Nat) (frm to : Zone) (he : Event.zone old new frm to ∈ g.evs)
    (hd : (downOf g old).isSome = true)
    (hm : (frm = .battlefield ∧ to ≠ .battlefield) ∨ (frm = .stack ∧ to ≠ .battlefield)) :
    (old : Int) ∈ revealed (revealE.run g) := by
  have hl : old ∈ leftDown g := List.mem_filterMap.mpr ⟨_, he, by
    simp only [leaves, hd, Bool.true_and]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> simp [h2]⟩
  have := foldl_has (leftDown g) g old hl
  show (old : Int) ∈ revealed { revealAll g with objs := g.objs.map (fun o => o) }
  exact this

/-- THEOREM: a reveal not made before is an event of the log (triggers can see it, Event.ext 1) -/
theorem revealOne_event (g : Game) (i : Nat) (hn : (revealed g).contains (i : Int) = false) :
    Event.ext revTag [(i : Int)] ∈ (revealOne g i).evs := by
  unfold revealOne; rw [if_neg (by rw [hn]; decide)]; simp [Ext.emit]

end CR.RevealLoop
