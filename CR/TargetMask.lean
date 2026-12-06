import CR.GameValid
/-!
# 608.2b partly illegal targets

"If some targets are illegal, the spell or ability doesn't perform any actions on them or make
any of those targets perform any actions." Every effect is rewritten once at resolution: each
instruction naming an object that was chosen as a target and is now illegal is dropped.
Objects the effect names that were not targets are left alone. Player targets are not object
ids and are not masked here (HOLES-FILLED: player-target legality lives with 115.x).
-/
namespace CR.GameValid
open CR CR.Gm CR.SB

/-- the object ids an instruction acts on -/
def primObj : Prim → Option Nat
  | .dmg t _ | .plus t _ | .minus t _ => some t
  | _ => none

def primOk (ok : Nat → Bool) (p : Prim) : Bool := (primObj p).all ok

def EffI.mask (ok : Nat → Bool) : EffI → EffI
  | .prims src ps => .prims src (ps.filter (primOk ok))
  | .leave t z => if ok t then .leave t z else .prims t []
  | .token p => .token p
  | .first q z => .first q z
  | .tap t on => if ok t then .tap t on else .prims t []
  | .control t pl => if ok t then .control t pl else .prims t []
  | .seq a b => .seq (a.mask ok) (b.mask ok)

/-- every object an effect acts on directly -/
def EffI.objs : EffI → List Nat
  | .prims _ ps => ps.filterMap primObj
  | .leave t _ | .tap t _ | .control t _ => [t]
  | .token _ | .first _ _ => []
  | .seq a b => a.objs ++ b.objs

/-- the legality mask at resolution: a non-target is always fine, a target must still be legal -/
def tmask (tgt : List Nat) (legal : Nat → Bool) (t : Nat) : Bool := !tgt.contains t || legal t

/-- the effect table with every illegal target masked out, incl. counter/copy targets -/
def maskTbl (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (tgt : (Nat × Nat) → List Nat)
    (legal : Nat → Bool) : (Nat × Nat) → EffI × Option Nat × Option Nat := fun y =>
  let ok := tmask (tgt y) legal
  ((tbl y).1.mask ok, (tbl y).2.1.filter ok, (tbl y).2.2.filter ok)

/-! ## Theorems (all effects) -/

/-- 608.2b: after masking, the effect acts only on objects that are fine -/
theorem mask_objs (ok : Nat → Bool) : ∀ (e : EffI), ∀ t ∈ (e.mask ok).objs, ok t = true
  | .prims src ps, t, h => by
    simp only [EffI.mask, EffI.objs, List.mem_filterMap, List.mem_filter] at h
    obtain ⟨p, ⟨_, hp⟩, ho⟩ := h
    simp only [primOk, ho] at hp; simpa using hp
  | .leave t' z, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.objs]
  | .token _, t, h => by simp [EffI.mask, EffI.objs] at h
  | .first _ _, t, h => by simp [EffI.mask, EffI.objs] at h
  | .tap t' on, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.objs]
  | .control t' pl, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.objs]
  | .seq a b, t, h => by
    simp only [EffI.mask, EffI.objs, List.mem_append] at h
    rcases h with h | h
    · exact mask_objs ok a t h
    · exact mask_objs ok b t h

/-- 608.2b: no instruction acts on a target that has become illegal -/
theorem no_illegal_target (tgt : List Nat) (legal : Nat → Bool) (e : EffI) (t : Nat)
    (ht : t ∈ tgt) (hl : legal t = false) : t ∉ (e.mask (tmask tgt legal)).objs := by
  intro h
  have := mask_objs _ e t h
  simp [tmask, hl] at this; exact this ht

/-- objects that were never targets are untouched by masking -/
theorem mask_nontargets (tgt : List Nat) (legal : Nat → Bool) :
    ∀ (e : EffI), (∀ t ∈ e.objs, t ∉ tgt) → e.mask (tmask tgt legal) = e
  | .prims src ps, h => by
    simp only [EffI.mask, EffI.prims.injEq, true_and]
    apply List.filter_eq_self.mpr
    intro p hp
    cases ho : primObj p with
    | none => simp [primOk, ho]
    | some t =>
      have := h t (List.mem_filterMap.mpr ⟨p, hp, ho⟩)
      simp [primOk, ho, tmask, this]
  | .leave t z, h => by
    have := h t (by simp [EffI.objs]); simp [EffI.mask, tmask, this]
  | .token _, _ => rfl
  | .first _ _, _ => rfl
  | .tap t on, h => by
    have := h t (by simp [EffI.objs]); simp [EffI.mask, tmask, this]
  | .control t pl, h => by
    have := h t (by simp [EffI.objs]); simp [EffI.mask, tmask, this]
  | .seq a b, h => by
    simp only [EffI.mask]
    rw [mask_nontargets tgt legal a (fun t ht => h t (by simp [EffI.objs, ht])),
        mask_nontargets tgt legal b (fun t ht => h t (by simp [EffI.objs, ht]))]

/-- all targets still legal: the effect is exactly as written -/
theorem mask_all_legal (tgt : List Nat) (legal : Nat → Bool) (hl : ∀ t ∈ tgt, legal t = true) :
    ∀ (e : EffI), e.mask (tmask tgt legal) = e := by
  have hok : ∀ t, tmask tgt legal t = true := by
    intro t; by_cases h : t ∈ tgt
    · simp [tmask, hl t h]
    · simp [tmask, h]
  intro e
  induction e with
  | prims src ps => simp only [EffI.mask, EffI.prims.injEq, true_and]; exact List.filter_eq_self.mpr fun p _ => by simp only [primOk]; cases primObj p <;> simp [hok]
  | leave t z => simp [EffI.mask, hok]
  | token _ => rfl
  | first _ _ => rfl
  | tap t on => simp [EffI.mask, hok]
  | control t pl => simp [EffI.mask, hok]
  | seq a b iha ihb => simp [EffI.mask, iha, ihb]

end CR.GameValid
