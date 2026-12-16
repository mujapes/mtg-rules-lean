import CR.CopySpellLoop
set_option linter.deprecated false
/-!
# R96 (bundle B4): tokens that are copies, on the loop's own token and copy functions

No new mover. The loop creates a token whose profile is read from the game as the effect resolves
(`EffI.tokenOf`, run by `EffI.run`), copies a stack object (`copyWG`) and resolves it
(`moveStackObj`). Here: the effect "create a token that's a copy of object t" as card data on
`EffI.tokenOf` (`copyTokE`: the copied object's characteristics now in use, as changed by the copy
effect's own exception `mod`, under the creating player's control, as a new object), and what the
loop does with it for every game.

* copy_nonexistent: the object to copy is not there: no token, nothing happens
* copy_nonperm_none: the object to copy is an instant or sorcery card: no token
* copy_enters_as_copy: the token is a copy AS it enters: one creation, one event, and the "enters
  tapped" replacement in force is asked about the object with the COPIED characteristics
* copy_of_copy: what the copy effect's exception gave the first copy is copied by a copy of it
* copy_reads_set_in_use: a permanent with an alternative set of characteristics in use (R96 faces)
  is copied with that set, not with the card's normal set; the token has no other set
* spell_copy_token: a resolving copy of a permanent spell: the token has the spell's
  characteristics, and no creation event is logged (only the zone change)
-/
namespace CR.CovR96c
open CR CR.Gm CR.GameValid CR.GameValidStack CR.CounterLoop CR.CopySpellLoop

/-- the profile of a token that is a copy of object t for player pl: the characteristics t has in
use now (its record p), as changed by the copy effect's exception `mod`, as a new object (no status,
counters, damage or attachment are copied: SB.Perm.reborn). Nothing if t is not there or is an
instant or sorcery card. -/
def copyPick (pl t : Nat) (mod : SB.Perm → SB.Perm) (g : Game) : Option SB.Perm :=
  (g.objs.find? (fun o => o.p.id == t && !o.p.nonperm)).map (fun o => ({ (mod o.p) with ctrl := pl }).reborn)

/-- "create a token that's a copy of t [except mod]" -/
def copyTokE (pl t : Nat) (mod : SB.Perm → SB.Perm) : EffI := .tokenOf (copyPick pl t mod)

/-- THEOREM (111.12): a token that would be a copy of an object that does not exist is not created:
the effect changes nothing at all. -/
theorem copy_nonexistent (pl t : Nat) (mod : SB.Perm → SB.Perm) (g : Game) (h : ∀ o ∈ g.objs, o.p.id ≠ t) :
    (copyTokE pl t mod).run g = g := by
  have e : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = none := by
    rw [List.find?_eq_none]; intro o ho; simp [h o ho]
  simp [copyTokE, EffI.run, copyPick, e]

/-- THEOREM (111.5, second sentence): a token that would be a copy of an instant or sorcery card is
not created: the effect changes nothing at all. -/
theorem copy_nonperm_none (pl t : Nat) (mod : SB.Perm → SB.Perm) (g : Game)
    (h : ∀ o ∈ g.objs, o.p.id = t → o.p.nonperm = true) :
    (copyTokE pl t mod).run g = g := by
  have e : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = none := by
    rw [List.find?_eq_none]; intro o ho
    by_cases hi : o.p.id = t
    · simp [h o ho hi]
    · simp [hi]
  simp [copyTokE, EffI.run, copyPick, e]

/-- the effect on an object that is there and is not an instant or sorcery: one token, the copy -/
theorem copy_run (pl t : Nat) (mod : SB.Perm → SB.Perm) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = some o) :
    (copyTokE pl t mod).run g = create g (({ (mod o.p) with ctrl := pl }).reborn) := by
  simp [copyTokE, EffI.run, copyPick, hf]

/-- THEOREM (707.5): an object that enters the battlefield as a copy is a copy AS it enters; it does
not enter and then become one. The loop makes exactly one new object, with the copied name, card types
and subtypes from the start, logs exactly one event (its creation), and the "enters tapped"
replacement in force (Game.entT) is asked about the object with the copied characteristics: the
token is tapped exactly if that replacement says so for the copy. -/
theorem copy_enters_as_copy (pl t : Nat) (mod : SB.Perm → SB.Perm) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = some o) :
    ((copyTokE pl t mod).run g).objs = g.objs ++ [tokE g (({ (mod o.p) with ctrl := pl }).reborn)] ∧
    ((copyTokE pl t mod).run g).evs = g.evs ++ [.created g.fresh] ∧
    (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.name = (mod o.p).name ∧
    (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.ctype = (mod o.p).ctype ∧
    (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.subs = (mod o.p).subs ∧
    (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.ctrl = pl ∧
    (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.tapped = (g.entT (tokO g (({ (mod o.p) with ctrl := pl }).reborn)) || (tokenEntryMods g (tokO g (({ (mod o.p) with ctrl := pl }).reborn))).1) := by
  rw [copy_run pl t mod g o hf]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tokE_p, tokO]

/-- THEOREM (707.9a): what a copy effect's exception gives the copy is part of the copy's copiable
values: a copy of the copy (made by a copy effect with no exception) has the excepted name, card
types and subtypes, not the original's. Hypothesis on the state only: no object has the next id. -/
theorem copy_of_copy (pl pl2 t : Nat) (mod : SB.Perm → SB.Perm) (g : Game) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = some o)
    (hfr : ∀ y ∈ g.objs, y.p.id ≠ g.fresh) (hm : (mod o.p).nonperm = false) :
    ∃ x ∈ ((copyTokE pl2 g.fresh id).run ((copyTokE pl t mod).run g)).objs,
      x.p.id = g.fresh + 1 ∧ x.token = true ∧ x.p.ctrl = pl2 ∧
      x.p.name = (mod o.p).name ∧ x.p.ctype = (mod o.p).ctype ∧ x.p.subs = (mod o.p).subs := by
  rw [copy_run pl t mod g o hf]
  have hn : g.objs.find? (fun o => o.p.id == g.fresh && !o.p.nonperm) = none := by
    rw [List.find?_eq_none]; intro y hy; simp [hfr y hy]
  have h2 : (create g (({ (mod o.p) with ctrl := pl }).reborn)).objs.find? (fun o => o.p.id == g.fresh && !o.p.nonperm) =
      some (tokE g (({ (mod o.p) with ctrl := pl }).reborn)) := by
    have hc : (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.nonperm = false := by
      simpa [SB.Perm.nonperm, tokE_p, tokO] using hm
    have hi : (tokE g (({ (mod o.p) with ctrl := pl }).reborn)).p.id = g.fresh := by simp [tokE_p, tokO]
    simp only [create, List.find?_append, hn, Option.none_or, List.find?_cons, hi, hc, beq_self_eq_true, Bool.not_false, Bool.and_self, List.find?_nil]
  rw [copy_run pl2 g.fresh id _ _ h2]
  refine ⟨_, (create_new _ _).2.2, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [tokE_p, tokO, create]

/-- THEOREM (719.3d; the same reading for a double-faced permanent, 707.8): a copy of a permanent
printed with alternative sets of characteristics (R96: GO.nrm present) that has the set f in use
(a prototyped permanent, a modal double-faced permanent with its back face up) has the
characteristics of f, the set in use, and not the card's normal set n; the token itself has no
other set (it is not a card with a second frame or face). -/
theorem copy_reads_set_in_use (pl t : Nat) (g : Game) (o : GO) (n f q : SB.Perm)
    (hf : g.objs.find? (fun o => o.p.id == t && !o.p.nonperm) = some o)
    (_hn : o.nrm = some n) (hw : o.p = wear f q) :
    ∃ x ∈ ((copyTokE pl t id).run g).objs, x.p.id = g.fresh ∧ x.token = true ∧
      x.p.name = f.name ∧ x.p.power = f.power ∧ x.p.tough = f.tough ∧ x.p.ctype = f.ctype ∧ x.p.color = f.color ∧
      x.nrm = none ∧ x.alt = [] := by
  rw [copy_run pl t id g o hf]
  refine ⟨_, (create_new _ _).2.2, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> simp [tokE_p, tokO, hw, wear]

/-- THEOREM (111.13): a copy of a permanent spell becomes a token as it resolves; the token has the
characteristics of the spell that became it (name, power, toughness, card types, subtypes, colour,
and the spell's printed sets), and it is not "created": the loop logs the zone change and no
creation event, so nothing that looks for a token being created (603.2 on Event.created) sees it.
Hypothesis on the state only: no object has the next id. -/
theorem spell_copy_token (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (faceUp : downNow s.g o.p.id = false)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hfr : ∀ y ∈ s.g.objs, y.p.id ≠ s.g.fresh) (hcp : (copyWG s t c).g.entCp (copyObj s c o) = 0) :
    (∃ x ∈ (moveStackObj (copyWG s t c).g s.g.fresh .battlefield).objs,
      x.token = true ∧ x.zone = .battlefield ∧ x.p.id = s.g.fresh + 1 ∧
      x.p.name = o.p.name ∧ x.p.power = o.p.power ∧ x.p.tough = o.p.tough ∧ x.p.ctype = o.p.ctype ∧
      x.p.subs = o.p.subs ∧ x.p.color = o.p.color ∧ x.nrm = o.nrm ∧ x.alt = o.alt) ∧
    (moveStackObj (copyWG s t c).g s.g.fresh .battlefield).evs[s.g.evs.length]? =
      some (.zone s.g.fresh (s.g.fresh + 1) .stack .battlefield) := by
  have hz := (List.find?_some hf); simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hn : s.g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = none := by
    rw [List.find?_eq_none]; intro y hy; simp [hfr y hy]
  have h2 : (copyWG s t c).g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = some (copyObj s c o) := by
    rw [copyWG_eq s t c o hc hf]; simp [List.find?_append, hn, copyObj, spellCopyObject, hz.2]
  refine ⟨⟨_, moveStack_obj _ _ .battlefield _ h2, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [copyObj, spellCopyObject]
  · simp only [entCopyZ_none _ _ _ _ hcp]; rw [copyWG_eq s t c o hc hf]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · rw [copyWG_eq s t c o hc hf] at h2 ⊢; simp [moveStackObj, h2, stackMoveEvents]

/-- THEOREM (707.10g): a copy of a spell of a card printed with alternative sets (a double-faced
permanent spell) is itself such a spell: it has the same printed sets and layout, and the same set
in use (back face up if the original has it up); the token it becomes as it resolves still has both
sets and the layout, with the name of the set that was in use on the stack. Hypothesis on the state
only: no object has the next id. -/
theorem faced_spell_copy (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (faceUp : downNow s.g o.p.id = false)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o)
    (hfr : ∀ y ∈ s.g.objs, y.p.id ≠ s.g.fresh) (hcp : (copyWG s t c).g.entCp (copyObj s c o) = 0) :
    (∃ y ∈ (copyWG s t c).g.objs, y.p.id = s.g.fresh ∧ y.zone = .stack ∧ y.copy = true ∧
      y.nrm = o.nrm ∧ y.alt = o.alt ∧ y.lay = o.lay ∧ y.altUp = o.altUp) ∧
    (∃ x ∈ (moveStackObj (copyWG s t c).g s.g.fresh .battlefield).objs,
      x.token = true ∧ x.zone = .battlefield ∧ x.nrm = o.nrm ∧ x.alt = o.alt ∧ x.lay = o.lay ∧ x.p.name = o.p.name) := by
  have hz := (List.find?_some hf); simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hn : s.g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = none := by
    rw [List.find?_eq_none]; intro y hy; simp [hfr y hy]
  have h2 : (copyWG s t c).g.objs.find? (fun o => o.p.id == s.g.fresh && o.zone == .stack) = some (copyObj s c o) := by
    rw [copyWG_eq s t c o hc hf]; simp [List.find?_append, hn, copyObj, spellCopyObject, hz.2]
  refine ⟨⟨copyObj s c o, List.mem_of_find?_eq_some h2, rfl, hz.2, rfl, ?_, ?_, ?_, ?_⟩,
    ⟨_, moveStack_obj _ _ .battlefield _ h2, ?_, rfl, ?_, ?_, ?_, ?_⟩⟩
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [GO.altUp, copyObj, spellCopyObject, spellCopyValues, faceUp]
  · simp [copyObj, spellCopyObject]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp [copyObj, spellCopyObject, faceUp]
  · simp only [entCopyZ_none _ _ _ _ hcp]; simp [entS, entO, copyObj, spellCopyObject, spellCopyValues, faceUp]

end CR.CovR96c
