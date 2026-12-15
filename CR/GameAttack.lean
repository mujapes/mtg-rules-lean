import CR.GameFlow
import CR.Declare
/-!
# Declaring attackers inside the game flow (508.1, 508.1a, 508.1f, 508.8)

* 508.1  as the declare attackers step begins (turn-based action, before priority) the
         active player declares attackers; legality = Declare.legal (restrictions +
         maximum requirements, proved there)
* 508.1a only untapped creatures the active player controls can be chosen
         and 302.6: not summoning sick (`sick`, set on every new object, cleared at its controller's untap)
* 508.1f declared attackers become tapped unless it has vigilance (702.20)
* 508.8  the flow's `attacked` flag is no longer an input: it is "some attacker declared"
-/
namespace CR.Gm
open CR

structure FA where
  fs : FS
  attackers : List Nat := []
  declared : Bool := false   -- 508.1 happens once per step; declaring no attackers is a declaration

/-- 508.1a candidates: untapped creatures of the active player on the battlefield -/
def eligible (g : Game) (ap : Nat) : List Nat :=
  (g.objs.filter fun o => (!detained g o.p.id && onBf o) && o.p.isCreature && seatAllowed g ap o.p.ctrl && !o.p.tapped && (!o.p.has SB.Flag.sick || (kw6 g o).testBit SB.Flag.haste) && !(kw6 g o).testBit SB.Flag.defender && !o.p.hasType SB.CT.battle).map (·.p.id)

def tapIds (as : List Nat) (g : Game) : Game :=
  { g with objs := g.objs.map fun o => if onBf o && as.contains o.p.id && !o.p.has SB.Flag.vigil then { o with p := { o.p with tapped := true } } else o }

/-- may declare now: declare attackers step, before anyone acted, nothing declared yet -/
def canDeclare (fa : FA) : Bool :=
  fa.fs.pos.step == .attackers && fa.fs.ps.passes == 0 && fa.fs.ps.s.stack.isEmpty && !fa.declared

def declare (r : Decl.Rules Nat) (fa : FA) (A : List Nat) : FA :=
  if canDeclare fa && Decl.legal r (eligible fa.fs.ps.s.g fa.fs.pos.active) A then
    { fs := { fa.fs with ps := { fa.fs.ps with s := { fa.fs.ps.s with g := tapIds A fa.fs.ps.s.g } } }, attackers := A, declared := true }
  else fa

/-- the flow with `attacked` taken from the declaration; a new turn forgets attackers -/
def moveA (t : Table) (abil : GO → List GPat) (eff : (Nat × Nat) → WG → WG) (fa : FA) (d : Option (Nat × Nat)) : FA :=
  let fs' := move t abil eff (!fa.attackers.isEmpty) fa.fs d
  { fs := fs', attackers := if fs'.pos.step = .untap then [] else fa.attackers,
    declared := if fs'.pos.step = .untap then false else fa.declared }

/-- 508.1a: every declared attacker was an eligible creature -/
theorem declared_eligible (r : Decl.Rules Nat) (fa : FA) (A : List Nat) (h : declare r fa A ≠ fa) :
    ∀ c ∈ (declare r fa A).attackers, c ∈ eligible fa.fs.ps.s.g fa.fs.pos.active := by
  unfold declare at *
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hl := hc.2
    simp only [Decl.legal, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact Decl.subs_sub _ _ hl.1.1
  · simp_all

/-- 508.1f: declared attackers are tapped -/
theorem declared_tapped (r : Decl.Rules Nat) (fa : FA) (A : List Nat) (h : declare r fa A ≠ fa) :
    ∀ o ∈ (declare r fa A).fs.ps.s.g.objs, onBf o = true → o.p.id ∈ (declare r fa A).attackers → o.p.has SB.Flag.vigil = false → o.p.tapped = true := by
  unfold declare at *
  split
  · intro o ho hb hm hv
    simp only [tapIds, List.mem_map] at ho
    obtain ⟨o0, _, rfl⟩ := ho
    by_cases hi : (onBf o0 && A.contains o0.p.id && !o0.p.has SB.Flag.vigil) = true
    · rw [if_pos hi]
    · exfalso; rw [if_neg hi] at hb hm hv; apply hi; simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true']; exact ⟨⟨hb, by simpa using hm⟩, hv⟩
  · rename_i hc; rw [if_neg hc] at h; exact absurd rfl h

/-- 508.8: no attackers declared -> the step after declare attackers is end of combat -/
theorem no_attackers_skip (t abil eff) (fa : FA) (d) (hs : fa.fs.pos.step = .attackers)
    (hd : fa.fs.ps.stepDone = true) (hn : fa.attackers = []) :
    (moveA t abil eff fa d).fs.pos.step = .endCombat := by
  simp [moveA, move, hd, advStep, hs, hn, advance]

/-- 302.6 + 702.10: every eligible attacker id belongs to an untapped creature, not sick or hasty, of the active player -/
theorem eligible_not_sick (g : Game) (ap i : Nat) (h : i ∈ eligible g ap) :
    ∃ o ∈ g.objs, o.p.id = i ∧ (o.p.has SB.Flag.sick = false ∨ (kw6 g o).testBit SB.Flag.haste = true) ∧ o.p.tapped = false ∧ seatAllowed g ap o.p.ctrl = true := by
  simp only [eligible, List.mem_map, List.mem_filter] at h
  obtain ⟨o, ⟨ho, hc⟩, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  exact ⟨o, ho, rfl, hc.1.1.2, hc.1.1.1.2, hc.1.1.1.1.2⟩

/-- 508.1: attackers are declared once per declare attackers step (also when none are chosen) -/
theorem declare_once (r : Decl.Rules Nat) (fa : FA) (A B : List Nat) (h : declare r fa A ≠ fa) :
    declare r (declare r fa A) B = declare r fa A := by
  unfold declare at *
  split
  · rename_i hc
    rw [if_neg]; simp [canDeclare]
  · simp_all

/-- 702.3b: a creature with defender is never an eligible attacker. -/
theorem eligible_no_defender (g : Game) (ap i : Nat) (h : i ∈ eligible g ap) :
    ∃ o ∈ g.objs, o.p.id = i ∧ (kw6 g o).testBit SB.Flag.defender = false := by
  simp only [eligible, List.mem_map, List.mem_filter] at h
  obtain ⟨o, ⟨ho, hc⟩, rfl⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact ⟨o, ho, rfl, hc.1.2⟩

end CR.Gm
