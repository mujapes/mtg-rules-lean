/-!
# GAP 187 (702.66b): delve pays only GENERIC mana of the total (after all increases/reductions):
each exiled card pays 1 generic.
# GAP 188 (702.69a): gravestorm counts permanents put into a graveyard from the battlefield this
turn (all players; tokens count even though they cease to exist).
# GAP 189 (702.72a-c): champion link: the leaves trigger returns only what THIS object's ETB exiled.
# GAP 190 (702.73a): changeling's CDA works in every zone (and outside the game).
# GAP 191 (702.75a): hideaway look-permission belongs to whoever controls the exiling permanent NOW.
-/
namespace CR.KwRecords6

-- 187: cost (colored list, generic); delve k pays min k generic, never colored
def delve (col : List Nat) (gen k : Nat) : List Nat × Nat := (col, gen - k)
theorem delve_no_colored (col : List Nat) (g k : Nat) : (delve col g k).1 = col := rfl
theorem delve_bound (col : List Nat) (g k : Nat) (h : k ≤ g) : (delve col g k).2 + k = g := by
  simp [delve]; omega

-- 188: log of zone moves this turn (fromBf, toGy, isToken)
def gravestorm (log : List (Bool × Bool × Bool)) : Nat := (log.filter (fun e => e.1 && e.2.1)).length
theorem tokens_count (log) : gravestorm ((true, true, true) :: log) = gravestorm log + 1 := by
  simp [gravestorm, List.filter]

-- 189: link table: (ability source object id) -> exiled card ids
def returns (links : List (Nat × Nat)) (src : Nat) : List Nat := (links.filter (·.1 == src)).map (·.2)
theorem champion_own_only (links) (src c : Nat) (h : c ∈ returns links src) : (src, c) ∈ links := by
  unfold returns at h
  rw [List.mem_map] at h
  obtain ⟨⟨a, b⟩, hm, hb⟩ := h
  rw [List.mem_filter] at hm
  have : a = src := by simpa using hm.2
  subst this; subst hb; exact hm.1

-- 190
def creatureTypesOf (changeling : Bool) (printed : List String) (_zone : Nat) : List String :=
  if changeling then ["ALL"] else printed
theorem changeling_any_zone (p : List String) (z z' : Nat) : creatureTypesOf true p z = creatureTypesOf true p z' := rfl

-- 191
def mayLook (ctrlOfExiler : Nat) (who : Nat) : Bool := who == ctrlOfExiler
theorem look_moves (a b : Nat) (h : a ≠ b) : mayLook b a = false ∧ mayLook b b = true := by
  simp [mayLook, h]

end CR.KwRecords6
