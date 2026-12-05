import CR.Phasing
import CR.GameLayers
/-!
# 708 face-down objects — morph 702.37, megamorph, disguise 702.168, manifest 701.40, cloak

One general rule: a face-down object's COPIABLE values (708.2) are a profile (2/2, no name, no
text, no subtypes, no mana cost; disguise/cloak add ward {2}) instead of its printed card. Every
face-down mechanic only differs in the profile and in which turn-face-up procedure is allowed.
* 708.2   profile replaces printed values as the BASE of the layer system (so layers still apply)
* 708.2b  turning a face-down permanent face down does nothing
* 708.8   turning face up is a special action (116.2b): same object, no zone change, no ETB;
          its printed values become the base again
-/
namespace CR.Gm
open CR

def downOf (g : Game) (i : Nat) : Option ((Int × Int) × Nat) := (g.down.find? (·.1 == i)).map (·.2)

/-- 708.2: base P/T read through the face-down status -/
def baseFD (base : Nat → Int × Int) (g : Game) (i : Nat) : Int × Int :=
  match downOf g i with
  | some prof => prof.1
  | none => base i

/-- 708.2a/701.40a/702.37c: turn face down with a profile; already face down: nothing (708.2b) -/
def turnDown (g : Game) (i : Nat) (prof : (Int × Int) × Nat) : Game :=
  if (downOf g i).isSome then g else { g with down := (i, prof) :: g.down }

/-- 708.8 / 702.37e / 702.168d / 701.40b: turn face up (procedure legality is the caller's) -/
def turnUp (g : Game) (i : Nat) : Game := { g with down := g.down.filter (·.1 != i) }

theorem turnDown_idem (g : Game) (i : Nat) (prof prof' : (Int × Int) × Nat) (h : (downOf g i).isSome) : turnDown g i prof' = g := by
  simp [turnDown, h]

/-- face-down base is the profile, whatever the printed card -/
theorem down_base (base : Nat → Int × Int) (g : Game) (i : Nat) (prof : (Int × Int) × Nat) (h : downOf g i = none) :
    baseFD base (turnDown g i prof) i = prof.1 := by
  have e : turnDown g i prof = { g with down := (i, prof) :: g.down } := by simp [turnDown, h]
  rw [e]; simp [baseFD, downOf]

/-- 708.8: turning face up restores the printed base -/
theorem up_base (base : Nat → Int × Int) (g : Game) (i : Nat) : baseFD base (turnUp g i) i = base i := by
  have : downOf (turnUp g i) i = none := by
    simp only [downOf, turnUp, Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter]
    intro x hx; have := hx.2; simp at this ⊢; omega
  simp [baseFD, this]

/-- 708.8: face up/down changes no zone, object or event (no ETB, no leave triggers) -/
theorem turn_no_event (g : Game) (i : Nat) (prof : (Int × Int) × Nat) :
    (turnDown g i prof).objs = g.objs ∧ (turnDown g i prof).evs = g.evs ∧
    (turnUp g i).objs = g.objs ∧ (turnUp g i).evs = g.evs := by
  unfold turnDown; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- other objects never see a face change -/
theorem up_other (base : Nat → Int × Int) (g : Game) (i j : Nat) (hij : j ≠ i) : baseFD base (turnUp g i) j = baseFD base g j := by
  have key : ∀ l : List (Nat × (Int × Int) × Nat),
      (l.filter (·.1 != i)).find? (·.1 == j) = l.find? (·.1 == j) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x.1 = j
      · have : x.1 ≠ i := by omega
        have hji : (j == i) = false := by simp [hij]
        simp [List.filter_cons, List.find?_cons, hx, this, hij]
      · have hij' : (i == j) = false := by simp; omega
        by_cases hi : x.1 = i <;> simp [List.filter_cons, List.find?_cons, hx, hi, ih, hij']
  have : downOf (turnUp g i) j = downOf g j := by simp only [downOf, turnUp, key]
  simp [baseFD, this]

end CR.Gm
