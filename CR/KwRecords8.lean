/-!
# GAP 197 (702.85a-c): cascade: exile until a nonland card with MV < spell MV; cast it only if the
RESULTING spell's MV is also < spell MV (split cards); then bottom the rest.
# GAP 198 (702.86a): annihilator: "defending player" = the player THAT creature attacks.
# GAP 199 (702.88a): rebound requires the spell to record cast-from-hand.
# GAP 200 (702.89a, 616.1): umbra armor vs regeneration: both replace destruction; the
affected object's controller picks which applies.
# GAP 201 (702.90b-c): infect: to players -> poison counters and NO life loss; to creatures -> counters.
-/
namespace CR.KwRecords8

-- 197: library as list of (isLand, mv, resultMv)
def cascadeHit (spellMv : Nat) : List (Bool × Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | (land, mv, rmv) :: rest => if !land && mv < spellMv then some (mv, rmv) else cascadeHit spellMv rest
def mayCast (spellMv : Nat) (hit : Option (Nat × Nat)) : Bool :=
  match hit with | some (_, rmv) => decide (rmv < spellMv) | none => false
theorem cascade_hit_lt (s : Nat) : ∀ lib mv rmv, cascadeHit s lib = some (mv, rmv) → mv < s
  | [], _, _, h => by simp [cascadeHit] at h
  | (l, m, r) :: rest, mv, rmv, h => by
    simp only [cascadeHit] at h
    split at h
    · simp at h; rename_i hc; simp at hc; omega
    · exact cascade_hit_lt s rest mv rmv h
example : mayCast 4 (some (3, 5)) = false := rfl   -- split card: halves fit, total does not

-- 198
def defenderOf (attacks : List (Nat × Nat)) (c : Nat) : Option Nat := (attacks.find? (·.1 == c)).map (·.2)
example : defenderOf [(1, 7), (2, 8)] 2 = some 8 := rfl

-- 199
inductive Z | hand | gy | exile | other deriving DecidableEq
def rebounds (castFrom : Z) : Bool := castFrom == .hand
theorem rebound_only_hand (z : Z) (h : rebounds z = true) : z = .hand := by cases z <;> simp_all [rebounds]

-- 200: candidate replacements, chooser = controller of affected
def applyChosen (cands : List String) (pick : Nat) : Option String := cands[pick]?
theorem chooser_any (a b : String) : applyChosen [a, b] 1 = some b ∧ applyChosen [a, b] 0 = some a := ⟨rfl, rfl⟩

-- 201: player state (life, poison)
def infectPlayer (life poison n : Nat) : Nat × Nat := (life, poison + n)
theorem infect_no_life_loss (l p n : Nat) : (infectPlayer l p n).1 = l := rfl
theorem infect_poison (l p n : Nat) : (infectPlayer l p n).2 = p + n := rfl

end CR.KwRecords8
