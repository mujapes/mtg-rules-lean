import CR.GameAttack
/-!
# Declaring blockers inside the game flow (509.1, 509.1a)

* 509.1  as the declare blockers step begins (turn-based action, before priority) the
         defending player declares blockers: (blocker, attacker) pairs; legality = Declare.legal
         over pairs (restrictions + maximum requirements, proved generically)
* 509.1a each blocker is an untapped creature the defending player or team controls, and it blocks
         a creature that is attacking (summoning sickness does not matter for blocking)
* blocking does not tap the blocker
* 701.60c: a permanent that can't block (its layer-6 abilities now, kw6: status bit, designation grants, Game.kweffs) is no candidate
-/
namespace CR.Gm
open CR

structure FB where
  fa : FA
  blocks : List (Nat × Nat) := []   -- (blocker id, attacker id)
  declaredB : Bool := false         -- 509.1 happens once; no blocks is a declaration

def blockersOf (g : Game) (dp : Nat) : List Nat :=
  (g.objs.filter fun o => (!detained g o.p.id && onBf o) && o.p.isCreature && seatAllowed g dp o.p.ctrl && !o.p.tapped && !(kw6 g o).testBit SB.Flag.cantBlock && !o.p.hasType SB.CT.battle).map (·.p.id)

/-- 702.14c + 702.16e: may blocker b block attacker a, as far as the attacker's live (kwP6)
landwalk and protection go: not if it walks a land quality the specified defender controls, or if it has
protection from a quality b has. Without a specified defender, use b's controller. Gone objects: no restriction here -/
def evOK (g : Game) (b a : Nat) (defender : Option Nat := none) : Bool :=
  match objById g a, objById g b with
  | some ao, some bo => !walksVs g ao (defender.getD bo.p.ctrl) && !protFrom g ao bo.p
  | _, _ => true

/-- 509.1a candidate pairs -/
def eligibleB (g : Game) (dp : Nat) (atk : List Nat) : List (Nat × Nat) :=
  (blockersOf g dp).flatMap fun b => atk.map fun a => (b, a)

def canBlock (fb : FB) : Bool :=
  fb.fa.fs.pos.step == .blockers && fb.fa.fs.ps.passes == 0 && fb.fa.fs.ps.s.stack.isEmpty && !fb.declaredB

def declareB (r : Decl.Rules (Nat × Nat)) (dp : Nat) (fb : FB) (B : List (Nat × Nat)) : FB :=
  if canBlock fb && Decl.legal r (eligibleB fb.fa.fs.ps.s.g dp fb.fa.attackers) B then { fb with blocks := B, declaredB := true } else fb

/-- 509.1a: every declared block pairs an untapped defending creature with a real attacker -/
theorem block_ok (r : Decl.Rules (Nat × Nat)) (dp : Nat) (fb : FB) (B : List (Nat × Nat)) :
    ∀ x ∈ (declareB r dp fb B).blocks, x ∉ fb.blocks →
      x.2 ∈ fb.fa.attackers ∧ ∃ o ∈ fb.fa.fs.ps.s.g.objs, o.p.id = x.1 ∧ o.p.tapped = false ∧ seatAllowed fb.fa.fs.ps.s.g dp o.p.ctrl = true := by
  intro x hx hn
  unfold declareB at hx
  split at hx
  · rename_i hc
    simp only [Bool.and_eq_true, Decl.legal, decide_eq_true_eq] at hc
    have hm := Decl.subs_sub _ _ hc.2.1.1 x hx
    simp only [eligibleB, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨b, hb, a, ha, rfl⟩ := hm
    simp only [blockersOf, List.mem_map, List.mem_filter] at hb
    obtain ⟨o, ⟨ho, hc2⟩, rfl⟩ := hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc2
    exact ⟨ha, o, ho, rfl, hc2.1.1.2, hc2.1.1.1.2⟩
  · exact absurd hx hn

/-- blocking changes no object (blockers stay untapped) -/
theorem block_keeps_game (r dp) (fb : FB) (B) : (declareB r dp fb B).fa = fb.fa := by
  unfold declareB; split <;> rfl

/-- 509.1a: a creature that is also a battle cannot be declared as a blocker. -/
theorem blocker_not_battle (g : Game) (dp id : Nat) (h : id ∈ blockersOf g dp) :
    ∃ o ∈ g.objs, o.p.id = id ∧ o.p.hasType SB.CT.battle = false := by
  simp only [blockersOf, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨o, ⟨ho, _, hb⟩, rfl⟩ := h
  exact ⟨o, ho, rfl, hb⟩

end CR.Gm
