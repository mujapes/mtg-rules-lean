import CR.GameValid
/-!
# 608.2b partly illegal targets

"If some targets are illegal, the spell or ability doesn't perform any actions on them or make
any of those targets perform any actions." Every effect is rewritten once at resolution: each
instruction naming an object that was chosen as a target and is now illegal is dropped.
Objects the effect names that were not targets are left alone. Targets are objects or players (Tgt); instructions on an illegal player target (damage,
life change) are dropped the same way.
-/
namespace CR.GameValid
open CR CR.Gm CR.SB

/-- the object ids an instruction acts on -/
def primObj : Prim → Option Nat
  | .dmg t _ | .plus t _ | .minus t _ => some t
  | _ => none

/-- the player an instruction acts on -/
def primPl : Prim → Option Nat
  | .dmgPl p _ _ | .life p _ => some p
  | _ => none

def primOk (ok okP : Nat → Bool) (p : Prim) : Bool := (primObj p).all ok && (primPl p).all okP

def EffI.mask (ok okP : Nat → Bool) : EffI → EffI
  | .prims src ps => .prims src (ps.filter (primOk ok okP))
  | .primsK src ps => .primsK src (ps.filter (primOk ok okP))
  | .leave t z => if ok t then .leave t z else .prims t []
  | .token p => .token p
  | .tokenOf pk => .tokenOf pk
  | .offerCopy player source => if ok source then .offerCopy player source else .prims source []
  | .prepareCopy source profile => .prepareCopy source profile
  | .emblem pl => .emblem pl   -- no target: "you get an emblem" (114.1)
  | .first q z => .first q z
  | .move t z => if ok t then .move t z else .prims t []
  | .tap t on => if ok t then .tap t on else .prims t []
  | .control t pl => if ok t then .control t pl else .prims t []
  | .desig t d on => if ok t then .desig t d on else .prims t []
  | .destroy t rz => if ok t then .destroy t rz else .prims t []
  | .sacrifice t rz => if ok t then .sacrifice t rz else .prims t []
  | .animate t => if ok t then .animate t else .prims t []
  | .typeC t st c cr sb e q dr => if ok t then .typeC t st c cr sb e q dr else .prims t []
  | .joinAtk t k n => if ok t then .joinAtk t k n else .prims t []
  | .book f hf => .book f hf
  | .lose w => .lose w
  | .gen f b hh hb => .gen f b hh hb
  | .delay s c k l p => .delay s c k l p
  | .attach a t => if ok t then .attach a t else .prims t []
  | .attachP a q => if okP q then .attachP a q else .prims a []
  | .putOnto t h => if ok h then .putOnto t h else .prims h []
  | .fromOut pl q z => .fromOut pl q z   -- no target: the card is outside the game (400.11c)
  | .bottom pl q => .bottom pl q   -- no target: library cards (401.4)
  | .arrange pl q tp k depth => .arrange pl q tp k depth   -- W1: no target
  | .draw pl => .draw pl   -- no target (121.1)
  | .putOntoC t => .putOntoC t   -- no target: the host is chosen as it enters (303.4f)
  | .under e pl => .under (e.mask ok okP) pl
  | .bind e k => .bind (e.mask ok okP) (fun n => (k n).mask ok okP)
  | .seq a b => .seq (a.mask ok okP) (b.mask ok okP)
  | .choose pl k imp d n f o => .choose pl k imp d n f (fun i => (o i).mask ok okP)
  | .look r k => .look r (fun i => (k i).mask ok okP)
  | .lookToken r k => .lookToken r (fun i => (k i).mask ok okP)


/-- every object or player an effect acts on directly -/
def primTg (p : Prim) : List Tgt := ((primObj p).map Tgt.obj).toList ++ ((primPl p).map Tgt.pl).toList

/-- the effect acts on t directly (for `bind`: for some value of "that card") -/
def EffI.Acts : EffI → Tgt → Prop
  | .prims _ ps, t => t ∈ ps.flatMap primTg
  | .primsK _ ps, t => t ∈ ps.flatMap primTg
  | .leave i _, t | .tap i _, t | .control i _, t | .desig i _ _, t | .destroy i _, t | .sacrifice i _, t | .animate i, t | .typeC i _ _ _ _ _ _ _, t | .joinAtk i _ _, t | .move i _, t | .attach _ i, t | .putOnto _ i, t | .offerCopy _ i, t => t = .obj i
  | .attachP _ q, t => t = .pl q
  | .draw _, _ | .bottom _ _, _ | .arrange _ _ _ _ _, _ | .token _, _ | .tokenOf _, _ | .emblem _, _ | .prepareCopy _ _, _ | .first _ _, _ | .delay _ _ _ _ _, _ | .book _ _, _ | .gen _ _ _ _, _ | .lose _, _ | .putOntoC _, _ | .fromOut _ _ _, _ => False
  | .under e _, t => e.Acts t
  | .seq a b, t => a.Acts t ∨ b.Acts t
  | .bind e k, t => e.Acts t ∨ ∃ n, (k n).Acts t
  | .choose _ _ _ _ _ _ o, t => ∃ i, (o i).Acts t
  | .look r k, t => ∃ i, (k i).Acts t
  | .lookToken r k, t => ∃ i, (k i).Acts t

/-- the legality mask at resolution: a non-target is always fine, a target must still be legal -/
def tmask (tgt : List Tgt) (legal : Tgt → Bool) (t : Tgt) : Bool := !tgt.contains t || legal t

def maskE (tgt : List Tgt) (legal : Tgt → Bool) (e : EffI) : EffI :=
  e.mask (fun i => tmask tgt legal (.obj i)) (fun p => tmask tgt legal (.pl p))

/-- the effect table with every illegal target masked out, incl. counter/copy targets -/
def maskTbl (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) (tgt : (Nat × Nat) → List Tgt)
    (legal : Tgt → Bool) : (Nat × Nat) → EffI × Option Nat × Option Nat := fun y =>
  let ok := fun i => tmask (tgt y) legal (.obj i)
  (maskE (tgt y) legal (tbl y).1, (tbl y).2.1.filter ok, (tbl y).2.2.filter ok)

/-- 708.4: a face-down spell has no printed instructions to resolve.
603.7c: a fired delayed trigger cannot act on an object that left its
expected zone. -/
def refTbl (g : Game) (tbl : (Nat × Nat) → EffI × Option Nat × Option Nat) : (Nat × Nat) → EffI × Option Nat × Option Nat := fun y =>
  if y.2 == 0 && spellUsesFaceDownProfile g y.1 then (.prims y.1 [], none, none) else
    let ok := refOk g y
    ((tbl y).1.mask ok (fun _ => true), (tbl y).2.1.filter ok, (tbl y).2.2.filter ok)

theorem faceDown_refTbl (g : Game) (table : (Nat × Nat) → EffI × Option Nat × Option Nat)
    (spell : Nat) (down : spellUsesFaceDownProfile g spell = true) :
    refTbl g table (spell, 0) = (.prims spell [], none, none) := by
  simp [refTbl, down]

/-! ## Theorems (all effects) -/

theorem primOk_tg (ok okP : Nat → Bool) (p : Prim) (h : primOk ok okP p = true) :
    ∀ t ∈ primTg p, (match t with | .obj i => ok i | .pl q => okP q) = true := by
  intro t ht
  simp only [primOk, Bool.and_eq_true] at h
  simp only [primTg, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at ht
  rcases ht with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
  · simpa [hi] using h.1
  · simpa [hq] using h.2

/-- 608.2b: after masking, the effect acts only on objects and players that are fine -/
theorem mask_acts (ok okP : Nat → Bool) : ∀ (e : EffI) (t : Tgt), (e.mask ok okP).Acts t →
    (match t with | .obj i => ok i | .pl q => okP q) = true
  | .prims src ps, t, h => by
    simp only [EffI.mask, EffI.Acts, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨_, hp⟩, ht⟩ := h
    exact primOk_tg ok okP p hp t ht
  | .primsK src ps, t, h => by
    simp only [EffI.mask, EffI.Acts, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨_, hp⟩, ht⟩ := h
    exact primOk_tg ok okP p hp t ht
  | .leave t' z, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .token _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .tokenOf _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .prepareCopy _ _, t, h | .emblem _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .book _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .lose _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .gen _ _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .delay _ _ _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .first _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .offerCopy _ _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .move t' z, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .tap t' on, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .control t' pl, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .destroy t' _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .sacrifice t' _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .desig t' d on, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .animate t', t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .typeC t' _ _ _ _ _ _ _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .joinAtk t' _ _, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .attach a t', t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .attachP a q, t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .putOnto a t', t, h => by
    unfold EffI.mask at h; split at h <;> simp_all [EffI.Acts]
  | .putOntoC _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .bottom _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .arrange _ _ _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .draw _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .fromOut _ _ _, t, h => by simp [EffI.mask, EffI.Acts] at h
  | .under e _, t, h => by
    simp only [EffI.mask, EffI.Acts] at h; exact mask_acts ok okP e t h
  | .seq a b, t, h => by
    simp only [EffI.mask, EffI.Acts] at h
    rcases h with h | h
    · exact mask_acts ok okP a t h
    · exact mask_acts ok okP b t h
  | .bind e k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h
    rcases h with h | ⟨n, h⟩
    · exact mask_acts ok okP e t h
    · exact mask_acts ok okP (k n) t h
  | .choose _ _ _ _ _ _ o, t, h => by
    simp only [EffI.mask, EffI.Acts] at h
    obtain ⟨i, h⟩ := h; exact mask_acts ok okP (o i) t h
  | .look _ k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h
    obtain ⟨i, h⟩ := h; exact mask_acts ok okP (k i) t h
  | .lookToken _ k, t, h => by
    simp only [EffI.mask, EffI.Acts] at h
    obtain ⟨i, h⟩ := h; exact mask_acts ok okP (k i) t h

/-- THEOREM (608.2b): no instruction acts on a target, object or player, that has become illegal -/
theorem no_illegal_target (tgt : List Tgt) (legal : Tgt → Bool) (e : EffI) (t : Tgt)
    (ht : t ∈ tgt) (hl : legal t = false) : ¬ (maskE tgt legal e).Acts t := by
  intro h
  have := mask_acts _ _ e t h
  cases t <;> simp [tmask, hl] at this <;> exact this ht

/-- THEOREM: with every target still legal, the effect is exactly as written -/
theorem mask_all_legal (tgt : List Tgt) (legal : Tgt → Bool) (hl : ∀ t ∈ tgt, legal t = true) :
    ∀ (e : EffI), maskE tgt legal e = e := by
  have hok : ∀ t, tmask tgt legal t = true := by
    intro t; by_cases h : t ∈ tgt
    · simp [tmask, hl t h]
    · simp [tmask, h]
  intro e; unfold maskE
  induction e with
  | prims src ps =>
    simp only [EffI.mask, EffI.prims.injEq, true_and]
    exact List.filter_eq_self.mpr fun p _ => by
      simp only [primOk]; cases primObj p <;> cases primPl p <;> simp [hok]
  | primsK src ps =>
    simp only [EffI.mask, EffI.primsK.injEq, true_and]
    exact List.filter_eq_self.mpr fun p _ => by
      simp only [primOk]; cases primObj p <;> cases primPl p <;> simp [hok]
  | leave t z => simp [EffI.mask, hok]
  | token _ => rfl
  | tokenOf _ => rfl
  | offerCopy _ _ => simp [EffI.mask, hok]
  | prepareCopy _ _ => rfl
  | emblem _ => rfl
  | book _ _ => rfl
  | lose _ => rfl
  | gen _ _ _ _ => rfl
  | delay _ _ _ _ _ => rfl
  | first _ _ => rfl
  | tap t on => simp [EffI.mask, hok]
  | control t pl => simp [EffI.mask, hok]
  | desig t d on => simp [EffI.mask, hok]
  | destroy t rz => simp [EffI.mask, hok]
  | sacrifice t rz => simp [EffI.mask, hok]
  | animate t => simp [EffI.mask, hok]
  | typeC t _ _ _ _ _ _ _ => simp [EffI.mask, hok]
  | joinAtk t _ _ => simp [EffI.mask, hok]
  | attach a t => simp [EffI.mask, hok]
  | attachP a q => simp [EffI.mask, hok]
  | putOnto a t => simp [EffI.mask, hok]
  | putOntoC _ => rfl
  | bottom _ _ => rfl
  | arrange _ _ _ _ => rfl
  | draw _ => rfl
  | fromOut _ _ _ => rfl
  | move t z => simp [EffI.mask, hok]
  | under e pl ih => simp [EffI.mask, ih]
  | seq a b iha ihb => simp [EffI.mask, iha, ihb]
  | bind e k ihe ihk => simp only [EffI.mask, ihe]; congr 1; funext n; exact ihk n
  | choose pl k imp d n f o ih => simp only [EffI.mask]; congr 1; funext i; exact ih i
  | look r k ih => simp only [EffI.mask]; congr 1; funext i; exact ih i
  | lookToken r k ih => simp only [EffI.mask]; congr 1; funext i; exact ih i

/-- THEOREM: objects and players that were never targets are untouched by masking -/
theorem mask_nontargets (tgt : List Tgt) (legal : Tgt → Bool) :
    ∀ (e : EffI), (∀ t, e.Acts t → t ∉ tgt) → maskE tgt legal e = e := by
  intro e; unfold maskE
  induction e with
  | prims src ps =>
    intro h
    simp only [EffI.mask, EffI.prims.injEq, true_and]
    apply List.filter_eq_self.mpr
    intro p hp
    have hn : ∀ t ∈ primTg p, t ∉ tgt := fun t ht =>
      h t (by simp only [EffI.Acts]; exact List.mem_flatMap.mpr ⟨p, hp, ht⟩)
    simp only [primOk, Bool.and_eq_true]
    constructor
    · cases ho : primObj p with
      | none => rfl
      | some i => have := hn (.obj i) (by simp [primTg, ho]); simp [tmask, this]
    · cases hq : primPl p with
      | none => rfl
      | some q => have := hn (.pl q) (by simp [primTg, hq]); simp [tmask, this]
  | primsK src ps =>
    intro h
    simp only [EffI.mask, EffI.primsK.injEq, true_and]
    apply List.filter_eq_self.mpr
    intro p hp
    have hn : ∀ t ∈ primTg p, t ∉ tgt := fun t ht =>
      h t (by simp only [EffI.Acts]; exact List.mem_flatMap.mpr ⟨p, hp, ht⟩)
    simp only [primOk, Bool.and_eq_true]
    constructor
    · cases ho : primObj p with
      | none => rfl
      | some i => have := hn (.obj i) (by simp [primTg, ho]); simp [tmask, this]
    · cases hq : primPl p with
      | none => rfl
      | some q => have := hn (.pl q) (by simp [primTg, hq]); simp [tmask, this]
  | leave t z => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | token _ => intro _; rfl
  | tokenOf _ => intro _; rfl
  | offerCopy _ t => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | prepareCopy _ _ => intro _; rfl
  | emblem _ => intro _; rfl
  | book _ _ => intro _; rfl
  | lose _ => intro _; rfl
  | gen _ _ _ _ => intro _; rfl
  | delay _ _ _ _ _ => intro _; rfl
  | first _ _ => intro _; rfl
  | tap t on => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | attach a t => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | attachP a q => intro h; have := h (.pl q) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | putOnto a t => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | putOntoC _ => intro _; rfl
  | bottom _ _ => intro _; rfl
  | arrange _ _ _ _ => intro _; rfl
  | draw _ => intro _; rfl
  | fromOut _ _ _ => intro _; rfl
  | control t pl => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | desig t d on => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | destroy t rz => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | sacrifice t rz => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | animate t => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | typeC t _ _ _ _ _ _ _ => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | joinAtk t _ _ => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | move t z => intro h; have := h (.obj t) (by simp [EffI.Acts]); simp [EffI.mask, tmask, this]
  | under e pl ih =>
    intro h; simp only [EffI.mask]
    rw [ih (fun t ht => h t (by simp only [EffI.Acts]; exact ht))]
  | seq a b iha ihb =>
    intro h
    simp only [EffI.mask]
    rw [iha (fun t ht => h t (by simp only [EffI.Acts]; exact Or.inl ht)),
        ihb (fun t ht => h t (by simp only [EffI.Acts]; exact Or.inr ht))]
  | bind e k ihe ihk =>
    intro h
    simp only [EffI.mask]
    rw [ihe (fun t ht => h t (by simp only [EffI.Acts]; exact Or.inl ht))]
    congr 1; funext n
    exact ihk n (fun t ht => h t (by simp only [EffI.Acts]; exact Or.inr ⟨n, ht⟩))
  | choose pl k imp d n f o ih =>
    intro h
    simp only [EffI.mask]
    congr 1; funext i
    exact ih i (fun t ht => h t (by simp only [EffI.Acts]; exact ⟨i, ht⟩))
  | look r k ih =>
    intro h
    simp only [EffI.mask]
    congr 1; funext i
    exact ih i (fun t ht => h t (by simp only [EffI.Acts]; exact ⟨i, ht⟩))
  | lookToken r k ih =>
    intro h
    simp only [EffI.mask]
    congr 1; funext i
    exact ih i (fun t ht => h t (by simp only [EffI.Acts]; exact ⟨i, ht⟩))

end CR.GameValid
