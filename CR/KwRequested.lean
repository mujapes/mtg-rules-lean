import CR.Casting
/-!
# Conspire, demonstrate, impending, firebending, living metal, compleated (R33 breadth)

Each keyword is a general rule over all objects/players, stated on the pieces the loop uses
(Mana pools, type flags, counters, the copy count of a cast trigger). Their costs and triggers sit
on the extension points: conspire's tap cost is the generic cast cost part (XCast, Kept: tapping),
its and demonstrate's copies are cast triggers, impending is an alternative cost (601.2b), firebending's
mana is added by its trigger, living metal and impending are layer-4 type rules, compleated a
replacement on the entering loyalty (614.1c).

* 702.78a conspire: two untapped creatures the caster controls, each sharing a colour with the spell;
  paid -> one copy.
* 702.144a demonstrate: copy or not; if copied, the chosen opponent copies too (0 or 2 copies).
* 702.176a impending N: paid -> enters with N time counters; not a creature while it has one; the
  controller's end step removes one.
* 702.189a firebending N: on attack, N red mana is added; kept through the steps of combat, emptied
  when combat ends (500.4 otherwise).
* 702.161a living metal: during its controller's turn it is an artifact creature in addition.
* 702.150a compleated: enters with its loyalty minus two per Phyrexian symbol paid with life.
-/
namespace CR.KwRequested
open CR

/-- 702.78a: the conspire cost choice: two distinct untapped creatures the caster controls, each
sharing a colour with the spell (colours as bit masks) -/
def conspireOK (untappedCtl : Nat → Bool) (colour : Nat → Nat) (spellCol : Nat) (cs : List Nat) : Bool :=
  match cs with
  | [a, b] => a != b && untappedCtl a && untappedCtl b && (colour a &&& spellCol) != 0 && (colour b &&& spellCol) != 0
  | _ => false

def conspireCopies (paid : Bool) : Nat := if paid then 1 else 0

theorem conspire_two (u col sc cs) (h : conspireOK u col sc cs = true) : cs.length = 2 := by
  unfold conspireOK at h; split at h
  · rfl
  · cases h

theorem conspire_colour (u col sc) (a b : Nat) (h : conspireOK u col sc [a, b] = true) :
    (col a &&& sc) ≠ 0 ∧ (col b &&& sc) ≠ 0 := by
  simp only [conspireOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact ⟨h.1.2, h.2⟩

/-- 702.144a: copies made by demonstrate -/
def demonstrateCopies (copy : Bool) : Nat := if copy then 2 else 0

theorem demonstrate_pair (c : Bool) : demonstrateCopies c = 0 ∨ demonstrateCopies c = 2 := by
  cases c <;> simp [demonstrateCopies]

/-- 702.176a: entering time counters, creature status, end-step removal -/
def impEnter (paid : Bool) (n : Nat) : Nat := if paid then n else 0
def impCreature (paid : Bool) (base : Bool) (time : Nat) : Bool := base && !(paid && decide (0 < time))
def impEnd (paid : Bool) (time : Nat) : Nat := if paid && decide (0 < time) then time - 1 else time

theorem imp_not_creature (base : Bool) (t : Nat) (ht : 0 < t) : impCreature true base t = false := by
  simp [impCreature, ht]

theorem imp_creature_after (base : Bool) : impCreature true base 0 = base := by simp [impCreature]

theorem imp_unpaid (base : Bool) (t : Nat) : impCreature false base t = base ∧ impEnd false t = t := by
  simp [impCreature, impEnd]

/-- THEOREM (702.176a): after N of the controller's end steps a paid impending permanent has no time counter -/
def impSteps : Nat → Nat → Nat
  | 0, t => t
  | k + 1, t => impSteps k (impEnd true t)

theorem imp_steps (k : Nat) : ∀ t, t ≤ k → impSteps k t = 0 := by
  induction k with
  | zero => intro t ht; simp [impSteps]; omega
  | succ k ih =>
    intro t ht; simp only [impSteps]; apply ih
    unfold impEnd; split <;> simp_all <;> omega

theorem imp_countdown (n : Nat) : impSteps n n = 0 := imp_steps n n (Nat.le_refl _)

/-- 702.189a: the trigger adds N {R}; combat steps keep it, the end of combat empties it -/
def fbAdd (m : Mana) (n : Nat) : Mana := { m with r := m.r + n }
def fbStepEnd (inCombat : Bool) (m : Mana) : Mana := if inCombat then m else {}

theorem fb_adds (m : Mana) (n : Nat) : (fbAdd m n).r = m.r + n ∧ (fbAdd m n).g = m.g := ⟨rfl, rfl⟩
theorem fb_kept (m : Mana) : fbStepEnd true m = m := rfl
theorem fb_emptied (m : Mana) : fbStepEnd false m = {} := rfl

/-- 702.161a: living metal: an artifact creature during its controller's turn -/
def lmCreature (active ctrl : Nat) (base : Bool) : Bool := base || active == ctrl

theorem lm_own_turn (pl : Nat) (base : Bool) : lmCreature pl pl base = true := by simp [lmCreature]
theorem lm_other_turn (a pl : Nat) (base : Bool) (h : a ≠ pl) : lmCreature a pl base = base := by
  simp [lmCreature, h]

/-- 702.150a: compleated: entering loyalty minus two per Phyrexian symbol paid with life -/
def compLoyalty (base life : Nat) : Nat := base - 2 * life

theorem comp_none (base : Nat) : compLoyalty base 0 = base := by simp [compLoyalty]
theorem comp_le (base life : Nat) : compLoyalty base life ≤ base := Nat.sub_le _ _
theorem comp_step (base life : Nat) (h : 2 * (life + 1) ≤ base) : compLoyalty base (life + 1) + 2 = compLoyalty base life := by
  simp [compLoyalty]; omega

end CR.KwRequested
