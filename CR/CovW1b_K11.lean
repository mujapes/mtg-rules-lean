import CR.CovW1_K11
import CR.CounterLoop
/-!
# W1b K11: copies of spells (copyWG) and copies of face-down permanents, on the machine

The loop's spell copy `copyWG s t c` (707.10) puts a new object on the stack (a spell: 112.1a) that
has the copied spell's characteristics record and its printed sets of characteristics and layout
(GO.alt / GO.nrm / GO.lay), so a copy of a prototyped spell or of a prepare spell is one too
(719.3c, 723.3d); a copy of a permanent spell becomes a token as it resolves (707.10f, via
moveStackObj). A face-down permanent that becomes a copy keeps its face-down status, which the loop
reads after the copiable values (708.10, layer 1b after 1a: 613.2). Quantified over every state.
-/
namespace CR.CovW1b_K11
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- SCHEMA (112.1a, 707.10, 719.3c, 723.3d): copying spell t puts on the stack a new object (next id) that
is a copy, is in the stack zone and on top of the stack, and has t's characteristics (except id,
controller and designations) and t's printed alternatives and layout -/
theorem copy_spell (s : WG) (t : Nat) (c : Option Nat) (o : GO)
    (faceUp : downNow s.g o.p.id = false)
    (hc : stackRestricted s.g t 1 = false)
    (hf : s.g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) :
    ∃ x ∈ (copyWG s t c).g.objs, x.p.id = s.g.fresh ∧ x.zone = .stack ∧ x.copy = true ∧
      x.p = { o.p with id := s.g.fresh, ctrl := c.getD o.p.ctrl, bctl := none, des := [] } ∧
      x.alt = o.alt ∧ x.nrm = o.nrm ∧ x.lay = o.lay ∧ (copyWG s t c).stack.head? = some (s.g.fresh, 0) := by
  have hz : o.zone = .stack := by have := List.find?_some hf; simp at this; exact this.2
  refine ⟨spellCopyObject s c o,
    ?_, rfl, hz, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [copyWG, hc, hf]
  · simp [spellCopyObject, spellCopyValues, faceUp]
  · simp [spellCopyObject, faceUp]
  · simp [spellCopyObject, faceUp]
  · simp [spellCopyObject, faceUp]
  · simp [copyWG, hc, hf]

/-- SCHEMA 707.10f / 608.3f: a copy of a permanent spell that resolves onto the battlefield becomes a
token permanent -/
theorem copy_resolves_token (g : Game) (t : Nat) (o : GO)
    (hf : g.objs.find? (fun o => o.p.id == t && o.zone == .stack) = some o) (hc : o.copy = true) :
    ∃ x ∈ (moveStackObj g t .battlefield).objs, x.p.id = g.fresh ∧ x.zone = .battlefield ∧ x.token = true := by
  refine ⟨_, CR.CounterLoop.moveStack_obj g t .battlefield o hf, ?_, rfl, by simp [hc]⟩
  simp [entS, entO]

/-- 708.10 and 613.2 (1b after 1a): a face-down permanent that becomes a copy keeps its face-down
status: the copy effect changes neither its id nor the face-down list, so every read of its face-down
profile (here the parameterised keyword base of layer 6) still gives the face-down values -/
theorem facedown_copy (t src : Nat) (exc : SB.Perm → SB.Perm → SB.Perm) (g : Game) (o : GO) (ho : o ∈ g.objs)
    (hd : downNow g o.p.id = true) :
    ∃ x ∈ ((CovW1_K11.copyE t src exc).run g).objs, x.p.id = o.p.id ∧
      downNow ((CovW1_K11.copyE t src exc).run g) x.p.id = true ∧
      kwpBase ((CovW1_K11.copyE t src exc).run g) x = downKwp g o.p.id := by
  have hk := (CovW1_K11.cpH_kept t src exc g o).1
  refine ⟨_, List.mem_map_of_mem ho, hk, ?_, ?_⟩
  · rw [hk]; exact hd
  · show (if downNow g _ then _ else _) = _
    rw [hk, if_pos hd]; rfl

/-- 111.4: a created token has the name and subtypes its creating effect sets (its profile) -/
theorem token_name_subs (g : Game) (p : SB.Perm) :
    ∃ x ∈ (create g p).objs, x.token = true ∧ x.p.name = p.name ∧ x.p.subs = p.subs := by
  refine ⟨tokE g p, by simp [create], rfl, ?_, ?_⟩ <;> simp [tokE, tokO, entO]

end CR.CovW1b_K11
