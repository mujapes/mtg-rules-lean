import CR.Combat
import CR.GameBlock
import CR.GameCombatStep
/-!
# Combat damage inside the game flow (510.1, 510.2)

* 510.1  as the combat damage step begins (turn-based action, before priority) each attacking
         and blocking creature assigns combat damage: an unblocked attacker to the defending
         player (510.1a), a blocked attacker among its blockers (510.1c), a blocker to the
         attacker it blocks (510.1d); the assignment is a choice (input), checked by `asgOK`
* 510.2  all of it is dealt at once (damageStep; order-free by GameCombat.combat_any_order)
* dealt exactly once per step (`dealt` flag)
Amounts: Combat.legal per attacker (trample 702.19b, deathtouch 702.2c) via assignOf.
HOLE (todo): 510.4 first/double strike step not yet a Turn step.
-/
namespace CR.Gm
open CR

structure FD where
  fb : FB
  dealt : Bool := false

def blockersFor (fb : FB) (a : Nat) : List Nat := (fb.blocks.filter (·.2 == a)).map (·.1)

/-- 510.1a/c/d: an assignment entry is allowed -/
def entryOK (fb : FB) (dp : Nat) : Nat × Tgt × Nat → Bool
  | (s, .pl p, _) => fb.fa.attackers.contains s && p == dp
  | (s, .obj t, _) =>
    (fb.fa.attackers.contains s && (blockersFor fb s).contains t) || fb.blocks.contains (s, t)

def permOf (g : Game) (i : Nat) : Option SB.Perm := (g.objs.find? fun o => o.p.id == i && onBf o).map (·.p)

def trampleOverPlaneswalkersFlag : Nat := 252

def trampleOverPlaneswalkers (g : Game) (attacker : Nat) : Bool :=
  (g.objs.find? fun o => o.p.id == attacker && onBf o).any fun creature =>
    (kwP6 g creature).any (·.1 == trampleOverPlaneswalkersFlag)

def atkOf (g : Game) (a : Nat) : CR.Attacker :=
  match permOf g a with
  | some p => ⟨p.power, p.has SB.Flag.trample || trampleOverPlaneswalkers g a, p.has SB.Flag.deathtouch⟩
  | none => ⟨0, false, false⟩

/-- blockers still on the battlefield, with lethal damage still needed (702.2) -/
def blkList (g : Game) (fb : FB) (a : Nat) : List CR.Blocker :=
  (blockersFor fb a).filterMap fun b => (permOf g b).map fun p => ⟨b, (p.tough - (p.damage : Int)).toNat⟩

def toPl (e : Nat × Tgt × Nat) : Bool := match e.2.1 with | .pl _ => true | .obj _ => false

/-- the per-attacker view of the assignment, in Combat.lean's form -/
def assignOf (g : Game) (fb : FB) (asg : List (Nat × Tgt × Nat)) (a : Nat) : CR.Assign :=
  ⟨(blkList g fb a).map (fun b => ((asg.filter fun e => e.1 == a && e.2.1 == .obj b.id).map (·.2.2)).sum),
   ((asg.filter fun e => e.1 == a && toPl e).map (·.2.2)).sum⟩

/-- 510.1a/c, 702.19b, 702.2c amounts: every attacker's split is legal by Combat.legal -/
def amountsOK (g : Game) (fb : FB) (asg : List (Nat × Tgt × Nat)) : Bool :=
  fb.fa.attackers.all fun a => CR.legal (atkOf g a) (blkList g fb a) (!(blockersFor fb a).isEmpty) (assignOf g fb asg a)

def asgOK (g : Game) (fb : FB) (dp : Nat) (asg : List (Nat × Tgt × Nat)) : Bool :=
  asg.all (entryOK fb dp) && amountsOK g fb asg

def canDeal (fd : FD) : Bool :=
  fd.fb.fa.fs.pos.step == .damage && fd.fb.fa.fs.ps.passes == 0 && fd.fb.fa.fs.ps.s.stack.isEmpty && !fd.dealt

def dealers (fb : FB) : List Nat := fb.fa.attackers ++ fb.blocks.map (·.1)

def setG (fd : FD) (g : Game) : FD :=
  { fd with fb := { fd.fb with fa := { fd.fb.fa with fs := { fd.fb.fa.fs with ps := { fd.fb.fa.fs.ps with s := { fd.fb.fa.fs.ps.s with g := g } } } } } }

def deal (dp : Nat) (fd : FD) (asg : List (Nat × Tgt × Nat)) : FD :=
  if canDeal fd && asgOK fd.fb.fa.fs.ps.s.g fd.fb dp asg then { setG fd (damageStep fd.fb.fa.fs.ps.s.g (dealers fd.fb) asg) with dealt := true }
  else fd

/-- 510.1a: damage to a player comes only from an attacker, and only to the defending player
(whether it was blocked is decided by the amounts check: 702.19b trample) -/
theorem player_damage_attacker (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true)
    (s p n) (hm : (s, Tgt.pl p, n) ∈ asg) : s ∈ fb.fa.attackers ∧ p = dp := by
  simp only [asgOK, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1 _ hm
  simp only [entryOK, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at this
  exact this

/-- 510.1a/c: each attacker with something to hit assigns exactly its power -/
theorem attacker_assigns_power (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true)
    (a : Nat) (ha : a ∈ fb.fa.attackers) (hk : (blockersFor fb a).isEmpty = true ∨ blkList g fb a ≠ []) :
    (assignOf g fb asg a).total = (atkOf g a).power := by
  simp only [asgOK, amountsOK, Bool.and_eq_true] at h
  have hl := List.all_eq_true.mp h.2 a ha
  exact CR.legal_total _ _ _ _ hl (by cases hk with | inl e => left; simp [e] | inr e => right; exact e)

/-- damage is dealt at most once per combat damage step -/
theorem deal_once (dp) (fd : FD) (a) (h : fd.dealt = true) : deal dp fd a = fd := by
  unfold deal; rw [if_neg]; simp [canDeal, h]

/-- 510.2: dealing combat damage moves and creates no objects (deaths come from the SBA check) -/
theorem deal_keeps_ids (dp) (fd : FD) (asg) :
    (deal dp fd asg).fb.fa.fs.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) =
      fd.fb.fa.fs.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold deal; split
  · exact damage_step_keeps_ids _ _ _
  · rfl

end CR.Gm
