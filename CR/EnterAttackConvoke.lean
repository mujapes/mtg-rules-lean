/-!
# GAP 174 (506.3d, 508.4, 702.49c) general: an object put onto the battlefield attacking is an
attacking creature but was never DECLARED; "whenever ~ attacks" (508.3a) fires only for declared
attackers. Ninjutsu, myriad, and every "enters attacking" share this.
# GAP 176 (702.51a-b): convoke: after the total cost is locked (601.2f), each tapped untapped
creature pays one generic or one mana of one of its colors.
-/
namespace CR.EnterAttackConvoke

structure Atk where
  id : Nat
  declared : Bool

def attackTriggers (as : List Atk) : List Nat := (as.filter (·.declared)).map (·.id)
def attacking (as : List Atk) : List Nat := as.map (·.id)

def enterAttacking (as : List Atk) (c : Nat) : List Atk := as ++ [⟨c, false⟩]

theorem entered_is_attacking (as : List Atk) (c : Nat) : c ∈ attacking (enterAttacking as c) := by
  simp [attacking, enterAttacking]
theorem entered_no_trigger (as : List Atk) (c : Nat) :
    attackTriggers (enterAttacking as c) = attackTriggers as := by
  simp [attackTriggers, enterAttacking]

-- 176: colored need list (color ids) + generic; creatures by color sets
/-- greedy check: each creature pays a needed color it has, else generic -/
def payWith : List (List Nat) → List Nat → Nat → Option (List Nat × Nat)
  | [], col, g => some (col, g)
  | cr :: rest, col, g =>
    match col.find? (cr.contains ·) with
    | some c => payWith rest (col.erase c) g
    | none => if g > 0 then payWith rest col (g - 1) else none

def convokeCovers (crs : List (List Nat)) (col : List Nat) (g : Nat) : Bool :=
  match payWith crs col g with
  | some ([], 0) => true
  | _ => false

theorem convoke_colorless_creatures (k : Nat) :
    payWith (List.replicate k []) [] k = some ([], 0) := by
  induction k with
  | zero => rfl
  | succ n ih => simp [List.replicate, payWith]; exact ih

example : convokeCovers [[1], [2]] [1] 1 = true := by decide
example : convokeCovers [[2]] [1] 0 = false := by decide

/-- exact rule: each creature independently chooses ANY needed color it has, or generic.
Exhaustive (the spec itself, all player choices). -/
def payAll : List (List Nat) → List Nat → Nat → Bool
  | [], col, g => col.isEmpty && g == 0
  | cr :: rest, col, g =>
    (col.eraseDups.filter (cr.contains ·)).any (fun c => payAll rest (col.erase c) g) ||
    (g > 0 && payAll rest col (g - 1))

/-- the greedy trap: greedy spends the two-color creature on green first and fails -/
example : convokeCovers [[1, 2], [1]] [2, 1] 0 = true := by decide
example : payAll [[1, 2], [1]] [1, 2] 0 = true := by decide
example : convokeCovers [[1, 2], [1]] [1, 2] 0 = false := by decide

end CR.EnterAttackConvoke
