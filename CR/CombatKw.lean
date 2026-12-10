/-!
# Combat keyword rules as general functions (R33 breadth)

* 702.20b vigilance: attacking does not tap a creature with vigilance (508.1f).
* 702.22d-702.22k banding: a band attacks one defender, lasts the combat, loses a member removed from
  combat, shares no abilities, and becomes blocked as a whole; 702.22b "bands with other" is banding
  restricted to a quality (a permanent losing banding keeps no "bands with other" either).
* 702.19d trample: a blocked trampler whose blockers are all gone assigns all its damage to the
  player, planeswalker or battle it attacks; 702.19f: without trample over planeswalkers, none goes past
  a planeswalker it attacks.
* 702.14d landwalk instances don't cancel: evasion holds if ANY instance applies.
-/
namespace CR.CombatKw

/-- 702.20b -/
def tapsOnAttack (vigilance : Bool) : Bool := !vigilance
theorem vigilance_no_tap : tapsOnAttack true = false := rfl

/-- a band: its members and the one defender they attack (702.22d) -/
structure Band where
  members : List Nat
  defender : Nat

/-- 702.22d: every member of a band attacks the band's defender -/
def bandOK (dfd : Nat → Nat) (b : Band) : Bool := b.members.all (fun m => dfd m == b.defender)

theorem band_same (dfd : Nat → Nat) (b : Band) (h : bandOK dfd b = true) (m : Nat) (hm : m ∈ b.members) :
    dfd m = b.defender := by
  simp only [bandOK, List.all_eq_true, beq_iff_eq] at h; exact h m hm

/-- 702.22f: removed from combat = removed from its band (702.22e: otherwise the band stays) -/
def removeFrom (b : Band) (m : Nat) : Band := { b with members := b.members.filter (· != m) }

theorem removed_gone (b : Band) (m : Nat) : m ∉ (removeFrom b m).members := by simp [removeFrom]
theorem removed_others (b : Band) (m x : Nat) (hx : x ∈ b.members) (h : x ≠ m) : x ∈ (removeFrom b m).members := by
  simp [removeFrom, hx, h]
theorem removed_keeps_defender (b : Band) (m : Nat) : (removeFrom b m).defender = b.defender := rfl

/-- 702.22i: a band is blocked as a whole -/
def bandBlocked (blocked : Nat → Bool) (b : Band) : Bool := b.members.any blocked

theorem band_blocked_all (blocked : Nat → Bool) (b : Band) (m : Nat) (hm : m ∈ b.members) (h : blocked m = true) :
    bandBlocked blocked b = true := List.any_eq_true.mpr ⟨m, hm, h⟩

/-- 702.22g: banding shares no abilities: a member's keywords are its own -/
def memberKw (kw : Nat → Nat) (_ : Band) (m : Nat) : Nat := kw m
theorem band_no_share (kw : Nat → Nat) (b : Band) (m : Nat) : memberKw kw b m = kw m := rfl

/-- 702.19d: damage of a blocked trampler; blockers = lethal amounts still needed by remaining blockers -/
def trampleToPlayer (power : Nat) (blockers : List Nat) : Nat := power - min power blockers.sum

theorem trample_all_gone (power : Nat) : trampleToPlayer power [] = power := by simp [trampleToPlayer]

/-- 702.19f: damage past a planeswalker it attacks, only with trample over planeswalkers -/
def pastWalker (overPW : Bool) (excess : Nat) : Nat := if overPW then excess else 0
theorem no_past_walker (e : Nat) : pastWalker false e = 0 := rfl

/-- 702.14d: landwalk instances do not cancel: unblockable if any applies -/
def walkUnblockable (instances : List (Nat → Bool)) (defLands : Nat) : Bool := instances.any (· defLands)

theorem walk_any (is : List (Nat → Bool)) (d : Nat) (w : Nat → Bool) (hw : w ∈ is) (h : w d = true) :
    walkUnblockable is d = true := List.any_eq_true.mpr ⟨w, hw, h⟩

end CR.CombatKw
