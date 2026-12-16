import CR.GameCombatStep
namespace CR.Gm

/-! ## 122.1c + 510.2 + 615.6: simultaneous combat damage to a permanent with a shield counter (R14)

All combat damage is dealt at once (510.2): the damage a shielded permanent would be dealt in one
combat damage step is ONE event, so the shield counter's prevention effect ("If damage would be
dealt to this permanent, prevent that damage and remove a shield counter from it", 122.1c)
prevents all of it and removes exactly one counter, however many sources assigned damage to it.
HOLES-FILLED R14-1 (CR reading, no local ruling: own call on 510.2 + 122.1c + 615.6/615.7).
`shMerge g l` keeps the first nonzero assignment to each permanent shielded in g (that one runs
through `prim .dmg`, which prevents it and removes one counter) and drops the others. -/
def shMerge (g : Game) : List (Nat × Tgt × Nat) → List Nat → List (Nat × Tgt × Nat)
  | [], _ => []
  | a :: l, seen => match a.2.1 with
    | .obj t => if shieldedAt g t && a.2.2 != 0 then
        (if seen.contains t then shMerge g l seen else a :: shMerge g l (t :: seen))
      else a :: shMerge g l seen
    | .pl _ => a :: shMerge g l seen

/-- Separate announcement entries for the same source and recipient
form one simultaneous damage event. Keep the first entry's position. -/
private def addDamageAssignment (part : Nat × Tgt × Nat) :
    List (Nat × Tgt × Nat) → List (Nat × Tgt × Nat)
  | [] => [part]
  | first :: rest =>
    if first.1 = part.1 ∧ first.2.1 = part.2.1 then
      (first.1, first.2.1, first.2.2 + part.2.2) :: rest
    else first :: addDamageAssignment part rest

def mergeDamageAssignments (assignments : List (Nat × Tgt × Nat)) : List (Nat × Tgt × Nat) :=
  assignments.foldl (fun events part => addDamageAssignment part events) []

/-- The amount assigned by a specific source to a specific recipient. -/
def assignedDamage (source : Nat) (recipient : Tgt) (assignments : List (Nat × Tgt × Nat)) : Nat :=
  (assignments.map (fun a => if a.1 = source ∧ a.2.1 = recipient then a.2.2 else 0)).sum

private theorem addDamageAssignment_amount (part : Nat × Tgt × Nat)
    (source : Nat) (recipient : Tgt) (events : List (Nat × Tgt × Nat)) :
    assignedDamage source recipient (addDamageAssignment part events) =
      assignedDamage source recipient events + assignedDamage source recipient [part] := by
  induction events with
  | nil => simp [addDamageAssignment, assignedDamage]
  | cons first rest ih =>
    obtain ⟨s, t, n⟩ := first
    obtain ⟨p, q, m⟩ := part
    simp only [addDamageAssignment]
    split
    · rename_i equal
      obtain ⟨rfl, rfl⟩ := equal
      simp only [assignedDamage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      split <;> omega
    · change assignedDamage source recipient ((s, t, n) :: addDamageAssignment (p, q, m) rest) =
        assignedDamage source recipient ((s, t, n) :: rest) + assignedDamage source recipient [(p, q, m)]
      simp only [assignedDamage, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Combining duplicate entries preserves every source/recipient amount,
even when their entries were separated in the announcement. -/
theorem mergeDamageAssignments_amount (source : Nat) (recipient : Tgt)
    (assignments : List (Nat × Tgt × Nat)) :
    assignedDamage source recipient (mergeDamageAssignments assignments) =
      assignedDamage source recipient assignments := by
  have total (input acc : List (Nat × Tgt × Nat)) :
      assignedDamage source recipient (input.foldl (fun events part => addDamageAssignment part events) acc) =
        assignedDamage source recipient acc + assignedDamage source recipient input := by
    induction input generalizing acc with
    | nil => simp [assignedDamage]
    | cons part rest ih =>
      rw [List.foldl_cons, ih, addDamageAssignment_amount]
      simp only [assignedDamage, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  simpa [mergeDamageAssignments, assignedDamage] using total assignments []

example : mergeDamageAssignments [(1, .obj 4, 2), (2, .obj 4, 5), (1, .obj 4, 3)] =
    [(1, .obj 4, 5), (2, .obj 4, 5)] := by decide

/-- with no shielded target the merge changes nothing (every earlier combat theorem holds) -/
theorem shMerge_none (g : Game) : ∀ (l : List (Nat × Tgt × Nat)) (seen : List Nat),
    (∀ a ∈ l, ∀ t, a.2.1 = .obj t → shieldedAt g t = false) → shMerge g l seen = l
  | [], _, _ => rfl
  | a :: l, seen, h => by
    obtain ⟨s, tg, n⟩ := a
    have ih := shMerge_none g l seen (fun b hb => h b (by simp [hb]))
    cases tg with
    | pl p => simp [shMerge, ih]
    | obj t => simp [shMerge, h (s, .obj t, n) (by simp) t rfl, ih]

/-- the merge only drops assignments: its result is a sublist -/
theorem shMerge_sub (g : Game) : ∀ (l : List (Nat × Tgt × Nat)) (seen : List Nat), (shMerge g l seen).Sublist l
  | [], _ => List.Sublist.slnil
  | a :: l, seen => by
    obtain ⟨s, tg, n⟩ := a
    cases tg with
    | pl p => exact (shMerge_sub g l seen).cons_cons _
    | obj t =>
      simp only [shMerge]; split
      · split
        · exact (shMerge_sub g l seen).cons _
        · exact (shMerge_sub g l _).cons_cons _
      · exact (shMerge_sub g l seen).cons_cons _

/-- once a shielded permanent has had its one event, no further nonzero assignment to it survives -/
theorem shMerge_seen (g : Game) (t : Nat) : ∀ (l : List (Nat × Tgt × Nat)) (seen : List Nat), t ∈ seen →
    ∀ a ∈ shMerge g l seen, a.2.1 = .obj t → shieldedAt g t = true → a.2.2 = 0
  | [], _, _ => by simp [shMerge]
  | (s, tg, n) :: l, seen, hs => by
    intro a ha hat hsh
    cases tg with
    | pl p =>
      simp only [shMerge, List.mem_cons] at ha
      rcases ha with rfl | ha
      · cases hat
      · exact shMerge_seen g t l seen hs a ha hat hsh
    | obj u =>
      simp only [shMerge] at ha
      split at ha
      · rename_i hc
        split at ha
        · exact shMerge_seen g t l seen hs a ha hat hsh
        · rcases List.mem_cons.mp ha with rfl | ha
          · simp at hat; subst hat; simp_all
          · exact shMerge_seen g t l (u :: seen) (List.mem_cons_of_mem _ hs) a ha hat hsh
      · rename_i hc
        rcases List.mem_cons.mp ha with rfl | ha
        · simp at hat; subst hat; simp_all
        · exact shMerge_seen g t l seen hs a ha hat hsh

/-- 122.1c + 510.2: the first nonzero assignment to a shielded permanent is kept (it is prevented
and removes one shield counter through prim) and every later one in the step is dropped -/
theorem shMerge_first (g : Game) (s t n : Nat) (l : List (Nat × Tgt × Nat)) (seen : List Nat)
    (ht : shieldedAt g t = true) (hn : n ≠ 0) (hs : t ∉ seen) :
    shMerge g ((s, .obj t, n) :: l) seen = (s, .obj t, n) :: shMerge g l (t :: seen) ∧
    ∀ a ∈ shMerge g l (t :: seen), a.2.1 = .obj t → a.2.2 = 0 := by
  refine ⟨by simp [shMerge, ht, hn, hs], fun a ha hat => shMerge_seen g t l (t :: seen) (by simp) a ha hat ht⟩

end CR.Gm
