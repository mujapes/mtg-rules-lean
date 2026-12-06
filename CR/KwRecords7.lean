/-!
# GAP 192 (702.76a): prowl reads a per-turn log of combat damage to players with the source's
creature types and controller SNAPSHOT at damage time.
# GAP 193 (702.79a, 704.5q): persist checks minus-one counters via LKI; plus-one and minus-one annihilate first.
# GAP 194 (702.80a): wither changes the RESULT of damage (counters) but it is still damage.
# GAP 195 (702.82b): devoured count stored on the permanent.
# GAP 196 (702.84a): unearth exile-replacement is an EFFECT on the object, survives ability loss.
-/
namespace CR.KwRecords7

-- 192: log entries snapshot (controller, types) at damage time
structure Hit where
  ctrl : Nat
  types : List String
def prowlOK (log : List Hit) (you : Nat) (myTypes : List String) : Bool :=
  log.any fun h => h.ctrl == you && h.types.any (myTypes.contains ·)
theorem prowl_snapshot (log : List Hit) (you : Nat) (ts : List String) (t : String) (ht : t ∈ ts) :
    prowlOK (⟨you, [t]⟩ :: log) you ts = true := by simp [prowlOK, ht]

-- 193: annihilation then persist check on LKI
def annihilate (p m : Nat) : Nat × Nat := (p - m, m - p)
def persistFires (lkiMinus : Nat) : Bool := lkiMinus == 0
theorem annihilate_one_side (p m : Nat) : (annihilate p m).1 = 0 ∨ (annihilate p m).2 = 0 := by
  simp [annihilate]; omega
theorem persist_again_after_plus (k : Nat) : persistFires (annihilate k k).2 = true := by
  simp [persistFires, annihilate]

-- 194
inductive Result | marked (n : Nat) | minusCounters (n : Nat)
def dmgResult (wither : Bool) (n : Nat) : Result := if wither then .minusCounters n else .marked n
def isDamage (_ : Result) : Bool := true                  -- lifelink etc. see the damage event
def amount : Result → Nat | .marked n => n | .minusCounters n => n
theorem wither_same_amount (w : Bool) (n : Nat) : amount (dmgResult w n) = n := by
  cases w <;> rfl

-- 195
structure Perm where devoured : Nat
theorem devoured_stored (k : Nat) : (Perm.mk k).devoured = k := rfl

-- 196: effects keyed to object, separate from abilities list
structure Obj where
  abilities : List String
  effects : List String
def loseAll (o : Obj) : Obj := { o with abilities := [] }
theorem unearth_survives (o : Obj) (h : "unearthExile" ∈ o.effects) : "unearthExile" ∈ (loseAll o).effects := h

end CR.KwRecords7
