import CR.CostMod
/-!
# 601.2h payment substitutes: convoke 702.51, improvise 702.126, delve 702.66 as ONE rule

They don't change the total cost (601.2f is locked); while paying it, each chosen object
(untapped creature / untapped artifact / graveyard card, used at most once) pays for ONE mana:
* delve, improvise: one GENERIC mana each (702.66a, 702.126a)
* convoke: one generic, OR one mana of that creature's color (702.51a)
`use` = the list of substitutions: (object id, Some color) for colored, (id, none) for generic.
A substitution that pays for something not left in the cost is illegal (the whole payment fails).
-/
namespace CR

/-- remove one mana of a color index 0..5 = w u b r g c, if present -/
def Mana.take1 (m : Mana) : Nat → Option Mana
  | 0 => if m.w > 0 then some { m with w := m.w - 1 } else none
  | 1 => if m.u > 0 then some { m with u := m.u - 1 } else none
  | 2 => if m.b > 0 then some { m with b := m.b - 1 } else none
  | 3 => if m.r > 0 then some { m with r := m.r - 1 } else none
  | 4 => if m.g > 0 then some { m with g := m.g - 1 } else none
  | 5 => if m.c > 0 then some { m with c := m.c - 1 } else none
  | _ => none

/-- one substitution against the remaining cost -/
def sub1 (c : Cost) : Option Nat → Option Cost
  | none => if c.generic > 0 then some { c with generic := c.generic - 1 } else none
  | some col => (c.colored.take1 col).map fun m => { c with colored := m }

/-- apply all substitutions; objects must be distinct (each used once) -/
def subAll (c : Cost) (use : List (Nat × Option Nat)) : Option Cost :=
  if (use.map (·.1)).Nodup then use.foldlM (fun c u => sub1 c u.2) c else none

def Mana.size (m : Mana) : Nat := m.w + m.u + m.b + m.r + m.g + m.c
def Cost.size (c : Cost) : Nat := c.colored.size + c.generic

theorem take1_size (m m' : Mana) (k : Nat) (h : m.take1 k = some m') : m'.size + 1 = m.size := by
  unfold Mana.take1 at h
  split at h <;> (try split at h) <;> simp_all [Mana.size] <;> (subst h; simp; omega)

theorem sub1_size (c c' : Cost) (u : Option Nat) (h : sub1 c u = some c') : c'.size + 1 = c.size := by
  cases u with
  | none => simp only [sub1] at h; split at h <;> simp_all [Cost.size]; subst h; simp; omega
  | some k =>
    simp only [sub1, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    have := take1_size _ _ _ hm; simp [Cost.size]; omega

theorem foldM_size (c : Cost) (use : List (Nat × Option Nat)) (c' : Cost)
    (h : use.foldlM (fun c u => sub1 c u.2) c = some c') : c'.size + use.length = c.size := by
  induction use generalizing c with
  | nil => simp at h; subst h; simp
  | cons u us ih =>
    simp only [List.foldlM_cons] at h
    cases hs : sub1 c u.2 with
    | none => simp [hs] at h
    | some c1 =>
      simp [hs] at h
      have h1 := ih c1 h; have h2 := sub1_size c c1 u.2 hs
      simp; omega

/-- each substitution pays for exactly one mana: what is left to pay in mana shrinks by exactly
the number of objects used (no more, no less) -/
theorem subAll_size (c c' : Cost) (use) (h : subAll c use = some c') : c'.size + use.length = c.size := by
  unfold subAll at h; split at h
  · exact foldM_size c use c' h
  · cases h

/-- 702.51a/702.66a/702.126a: an object is never used twice -/
theorem subAll_distinct (c c' : Cost) (use) (h : subAll c use = some c') : (use.map (·.1)).Nodup := by
  unfold subAll at h; split at h
  · assumption
  · cases h

/-- you can't substitute for more than the cost: more substitutions than mana fails -/
theorem subAll_bounded (c c' : Cost) (use) (h : subAll c use = some c') : use.length ≤ c.size := by
  have := subAll_size c c' use h; omega

end CR
