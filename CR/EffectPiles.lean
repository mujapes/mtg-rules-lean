import CR.ReplGame

/-! An effect can split live objects into temporary piles. The partition
is ordinary effect data and creating it does not move or reorder objects. -/
namespace CR.EffectPiles
open CR CR.Gm CR.GameValid

def affectedIDs (g : Game) (select : Game → GO → Bool) : List Nat :=
  ((g.objs.filter (select g)).map (·.p.id)).eraseDups

def pileLists (last : Nat) (assignments : List (Nat × Nat)) : List (List Nat) :=
  (List.range (last + 1)).map fun pile =>
    assignments.filterMap fun (object, label) => if label == pile then some object else none

/-- Choose a pile for each affected live object, then give the temporary
partition to the continuation. An out-of-range choice uses the final pile. -/
def withPiles (select : Game → GO → Bool) (last : Nat) (choose : Game → Nat → Nat)
    (use : List (List Nat) → EffI) : EffI :=
  ReplGame.lookL (fun g => affectedIDs g select) fun ids =>
    ReplGame.lookL (fun g => ids.map fun id => min (choose g id) last) fun labels =>
      use (pileLists last (ids.zip labels))

private theorem zip_choices (ids : List Nat) (choose : Nat → Nat) :
    ids.zip (ids.map choose) = ids.map (fun id => (id, choose id)) := by
  induction ids <;> simp_all

/-- 700.3b and 700.3c: the effect that uses the partition starts with
the original game, including all card identities, zones and pile order. -/
theorem withPiles_run (g : Game) (select : Game → GO → Bool) (last : Nat)
    (choose : Game → Nat → Nat) (use : List (List Nat) → EffI) :
    (withPiles select last choose use).run g =
      (use (pileLists last ((affectedIDs g select).map (fun id => (id, min (choose g id) last))))).run g := by
  simp only [withPiles, ReplGame.lookL_run, zip_choices]

/-- There are exactly as many piles as requested, including empty piles. -/
theorem pile_count (last : Nat) (assignments : List (Nat × Nat)) :
    (pileLists last assignments).length = last + 1 := by
  simp [pileLists]

/-- 700.3a: a selected object belongs to its assigned pile only. -/
theorem pile_member (ids : List Nat) (choose : Nat → Nat) (id pile last : Nat) (inRange : pile ≤ last) :
    id ∈ (pileLists last (ids.map fun i => (i, min (choose i) last))).getD pile [] ↔
      id ∈ ids ∧ pile = min (choose id) last := by
  have bound : pile < (List.range (last + 1)).length := by simpa using Nat.lt_succ_of_le inRange
  simp only [pileLists, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem_range, Option.map_some, Option.getD_some, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, present, rfl⟩, h⟩
    split at h
    · rename_i label
      cases h
      exact ⟨present, (beq_iff_eq.mp label).symm⟩
    · cases h
  · rintro ⟨present, rfl⟩
    exact ⟨_, ⟨id, present, rfl⟩, by simp⟩

theorem pile_exists (ids : List Nat) (choose : Nat → Nat) (id last : Nat) (present : id ∈ ids) :
    ∃ pile ≤ last, id ∈ (pileLists last (ids.map fun i => (i, min (choose i) last))).getD pile [] :=
  ⟨min (choose id) last, Nat.min_le_right _ _, (pile_member _ _ _ _ _ (Nat.min_le_right _ _)).mpr ⟨present, rfl⟩⟩

/-- 700.3d: an unassigned pile is empty and still has a place in the partition. -/
theorem pile_empty (assignments : List (Nat × Nat)) (pile last : Nat) (inRange : pile ≤ last)
    (unassigned : ∀ row ∈ assignments, row.2 ≠ pile) :
    (pileLists last assignments).getD pile [] = [] := by
  have bound : pile < (List.range (last + 1)).length := by simpa using Nat.lt_succ_of_le inRange
  simp only [pileLists, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem_range, Option.map_some, Option.getD_some]
  exact List.filterMap_eq_nil_iff.mpr fun row present => by simp [unassigned row present]

end CR.EffectPiles
