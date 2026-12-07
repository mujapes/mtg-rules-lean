import CR.LibOps
/-!
# (list model, superseded in the loop by CR/Dig.lean) 702.85 cascade / 701.57 discover as ONE "exile until a hit" rule
Exile cards from the top until a nonland card with mana value ≤ N (cascade: < source's MV,
i.e. N = mv-1; discover N: ≤ N). That card may be cast without paying (discover: or put in
hand); the rest go to the bottom in a random order. No hit => all exiled cards go to the bottom.
-/
namespace CR.DigList

def hit (isLand : Nat → Bool) (mv : Nat → Nat) (n : Nat) (c : Nat) : Bool := !isLand c && mv c ≤ n

/-- (misses exiled, the hit if any, rest of library) -/
def dig (p : Nat → Bool) : List Nat → List Nat × Option Nat × List Nat
  | [] => ([], none, [])
  | c :: r => if p c then ([], some c, r) else let (m, h, rest) := dig p r; (c :: m, h, rest)

theorem dig_misses (p : Nat → Bool) (l : List Nat) : ∀ c ∈ (dig p l).1, p c = false := by
  induction l with
  | nil => simp [dig]
  | cons a t ih => unfold dig; split <;> simp_all

theorem dig_hit (p : Nat → Bool) (l : List Nat) (c : Nat) (h : (dig p l).2.1 = some c) : p c = true := by
  induction l with
  | nil => simp [dig] at h
  | cons a t ih => unfold dig at h; split at h <;> simp_all

/-- every card is accounted for: misses ++ hit ++ rest = library -/
theorem dig_split (p : Nat → Bool) (l : List Nat) :
    (dig p l).1 ++ (dig p l).2.1.toList ++ (dig p l).2.2 = l := by
  induction l with
  | nil => simp [dig]
  | cons a t ih => unfold dig; split <;> simp_all

/-- no hit => the whole library was exiled -/
theorem dig_none (p : Nat → Bool) (l : List Nat) (h : (dig p l).2.1 = none) : (dig p l).1 = l := by
  induction l with
  | nil => simp [dig]
  | cons a t ih => unfold dig at h ⊢; split at h <;> simp_all

/-- finish: the misses (plus the hit if not cast/taken) go to the bottom in a random order.
`bot` = the chosen random order; `used` = the hit was cast or put in hand. -/
def finishOK (p : Nat → Bool) (l : List Nat) (used : Bool) (bot newLib : List Nat) : Prop :=
  let d := dig p l
  CR.Lib.shuffleOK (d.1 ++ (if used then [] else d.2.1.toList)) bot ∧ newLib = d.2.2 ++ bot

/-- nothing used: the new library holds exactly the old cards -/
theorem finish_perm (p : Nat → Bool) (l bot newLib : List Nat) (h : finishOK p l false bot newLib) :
    newLib.Perm l := by
  obtain ⟨hs, rfl⟩ := h
  simp only [CR.Lib.shuffleOK, Bool.false_eq_true, if_false] at hs
  have e := dig_split p l
  exact (List.perm_append_comm.trans (hs.append_right _)).trans (by rw [e])
end CR.DigList
