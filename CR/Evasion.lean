import CR.Block
/-!
# CR 702 evasion keywords as blocking restrictions (509.1b) on Block.lean

Each keyword is ONE general restriction over a block declaration, read from creature data
(flag bits, colors, artifact, power). All are "can't be blocked except by ..." rules, so the
empty declaration always satisfies them and a legal block always exists (evasion_exists).

* 702.9b  flying: blocked only by flying or reach (702.17b)
* 702.28b shadow: blocked only by shadow; shadow blocks only shadow
* 702.31b horsemanship: blocked only by horsemanship
* 702.36b fear: only by artifact and/or black creatures
* 702.13b intimidate: only by artifact creatures and/or creatures sharing a color
* 702.118b skulk: not by creatures with greater power
* 702.111b menace: not except by two or more creatures
* 702.14c landwalk, 702.16e protection (blocking part), "can't be blocked"
-/
namespace CR.Ev
open CR.Blk

structure Info where
  kw    : Nat → Nat         -- flag bits by object id (bit numbers below)
  col   : Nat → Nat         -- color bits (W=1 U=2 B=4 R=8 G=16)
  art   : Nat → Bool
  power : Nat → Int
  walk  : Nat → Nat := fun _ => 0   -- 702.14 landwalk: land-type bits the attacker walks
  dLands : Nat := 0                 -- land-type bits among the defending player's lands
  prot  : Nat → Nat := fun _ => 0   -- 702.16 protection from these color bits

def K.flying : Nat := 0
def K.reach : Nat := 1
def K.shadow : Nat := 2
def K.horse : Nat := 3
def K.fear : Nat := 4
def K.intim : Nat := 5
def K.skulk : Nat := 6
def K.menace : Nat := 7
/-- "can't be blocked" (509.1b restriction) -/
def K.unbl : Nat := 8
def black : Nat := 4

def has (I : Info) (i k : Nat) : Bool := (I.kw i).testBit k

/-- One blocker `b` may block attacker `a` as far as the single-blocker keywords go. -/
def pairOK (I : Info) (b a : Nat) : Bool :=
  (!has I a K.flying || has I b K.flying || has I b K.reach) &&
  (has I a K.shadow == has I b K.shadow) &&
  (!has I a K.horse || has I b K.horse) &&
  (!has I a K.fear || I.art b || (I.col b &&& black) != 0) &&
  (!has I a K.intim || I.art b || (I.col b &&& I.col a) != 0) &&
  (!has I a K.skulk || decide (I.power b ≤ I.power a)) &&
  (I.walk a &&& I.dLands) == 0 &&                     -- 702.14c
  !has I a K.unbl &&
  (I.prot a &&& I.col b) == 0                          -- 702.16e

/-- 702.111b: a menace attacker that is blocked at all has two or more blockers. -/
def menaceOK (I : Info) (D : List (BC × Nat)) : Bool :=
  D.all fun p => !has I p.2 K.menace || decide (2 ≤ (D.filter (·.2 == p.2)).length)

def evasion (I : Info) (D : List (BC × Nat)) : Bool :=
  D.all (fun p => pairOK I p.1.id p.2) && menaceOK I D

/-! ## Theorems (all creatures, all declarations) -/

/-- The empty block is always legal under evasion, so 509.1 always has a legal declaration. -/
theorem evasion_exists (I : Info) (dp : Nat) (bs : List BC) (atk : List Nat) reqs :
    ∃ D, CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true :=
  legal_exists dp bs atk (evasion I) reqs (by simp [evasion, menaceOK])

theorem legal_evasion (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true) : evasion I D = true := by
  simp only [CR.Decl.legal, rules, Bool.and_eq_true] at h; exact h.1.2.2

/-- 702.9b: in a legal block, a flyer is blocked only by flying or reach creatures. -/
theorem flying_blocked_by (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) (hf : has I p.2 K.flying = true) :
    has I p.1.id K.flying = true ∨ has I p.1.id K.reach = true := by
  have he := legal_evasion I dp bs atk reqs D h
  simp only [evasion, Bool.and_eq_true] at he
  have := List.all_eq_true.mp he.1 p hp
  simp only [pairOK, Bool.and_eq_true] at this
  have := this.1.1.1.1.1.1.1.1; simp [hf] at this; simpa using this

/-- 702.111b: a blocked menace creature has at least two blockers. -/
theorem menace_two (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) (hm : has I p.2 K.menace = true) :
    2 ≤ (D.filter (·.2 == p.2)).length := by
  have he := legal_evasion I dp bs atk reqs D h
  simp only [evasion, Bool.and_eq_true] at he
  have := List.all_eq_true.mp he.2 p hp
  simp [hm] at this; exact this

/-- 702.28b: shadow creatures and non-shadow creatures never block each other. -/
theorem shadow_matches (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) : has I p.2 K.shadow = has I p.1.id K.shadow := by
  have he := legal_evasion I dp bs atk reqs D h
  simp only [evasion, Bool.and_eq_true] at he
  have := List.all_eq_true.mp he.1 p hp
  simp only [pairOK, Bool.and_eq_true] at this
  simpa using this.1.1.1.1.1.1.1.2

theorem pair_of_legal (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) : pairOK I p.1.id p.2 = true := by
  have he := legal_evasion I dp bs atk reqs D h
  simp only [evasion, Bool.and_eq_true] at he
  exact List.all_eq_true.mp he.1 p hp

/-- 509.1b: a creature that can't be blocked is in no legal block. -/
theorem unblockable (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) : has I p.2 K.unbl = false := by
  have := pair_of_legal I dp bs atk reqs D h p hp
  simp only [pairOK, Bool.and_eq_true] at this; simpa using this.1.2

/-- 702.14c: an attacker walking a land type the defender has is in no legal block. -/
theorem landwalk (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) : (I.walk p.2 &&& I.dLands) = 0 := by
  have := pair_of_legal I dp bs atk reqs D h p hp
  simp only [pairOK, Bool.and_eq_true] at this; simpa using this.1.1.2

/-- 702.16e: no blocker shares a color the attacker has protection from. -/
theorem protection_block (I : Info) dp bs atk reqs D
    (h : CR.Decl.legal (rules (evasion I) reqs) (eligible dp bs atk) D = true)
    (p : BC × Nat) (hp : p ∈ D) : (I.prot p.2 &&& I.col p.1.id) = 0 := by
  have := pair_of_legal I dp bs atk reqs D h p hp
  simp only [pairOK, Bool.and_eq_true] at this; simpa using this.2

end CR.Ev
