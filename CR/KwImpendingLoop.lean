import CR.ExtStore
import CR.KwLivingMetalLoop
/-!
# CR 702.176a impending on the loop pieces (R47, GAPS 340 (5))
"If you cast this spell for its impending cost, it enters with N time counters on it" and
"As long as this permanent's impending cost was paid [it has a time counter], it's not a creature."
Time counters are a counter kind of Perm.ctrs (kind code CK.time = 4, next after CK.level = 3).
* entering: `entE id n`, a generic effect (EffI.gen) putting n time counters on object id;
* end step: `endE id`, a generic effect removing one time counter;
* layer 4: `tyImp hasImp base` = the loop's layer 4 with creature removed from an object having
  impending (card data `hasImp`) and a time counter (613.1d; removal after every add, as the
  rule's own effect: impending's text says "not a creature" independent of other effects' timestamps
  is an OWN CALL, R47: the ability's effect has the permanent's timestamp, earliest on entry).
R48: wired on the loop (LayerType.impE first in tyG, GameSpell.impEnt in finishSpell); was: hub need tyImp,
impending was paid; the end-step trigger uses endE as its effect.
-/
namespace CR.Gm
open CR CR.SB CR.GameValid

/-- 122.1 time counter: a kind code of Perm.ctrs -/
def tkind : Nat := 4

/-- Configured parameterised Suspend keyword identifier. -/
def suspendFlagTag : Nat := 115

theorem tkind_new : tkind ≠ CK.stun ∧ tkind ≠ CK.shield ∧ tkind ≠ CK.finality ∧ tkind ≠ CK.level := by
  simp [tkind, CK.stun, CK.shield, CK.finality, CK.level]

/-- the number of time counters on an object -/
def timeN (o : GO) : Nat := o.p.ctrs.count tkind

/-- put n time counters on object id -/
def addTime (id n : Nat) (o : GO) : GO :=
  if o.p.id = id then { o with p := { o.p with ctrs := o.p.ctrs ++ List.replicate n tkind } } else o

/-- remove one time counter from object id -/
def subTime (id : Nat) (o : GO) : GO :=
  if o.p.id = id then { o with p := { o.p with ctrs := o.p.ctrs.erase tkind } } else o

theorem addTime_kept (id n : Nat) : Kept (addTime id n) := by
  intro o; unfold addTime; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem subTime_kept (id : Nat) : Kept (subTime id) := by
  intro o; unfold subTime; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 702.176a entering: n time counters on object id (generic effect) -/
def entE (id n : Nat) : EffI := .gen (fun _ => addTime id n) (fun g => g) (fun _ => addTime_kept id n) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 702.176a end step: one time counter removed (generic effect) -/
def endE (id : Nat) : EffI := .gen (fun _ => subTime id) (fun g => g) (fun _ => subTime_kept id) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem addTime_n (id n : Nat) (o : GO) (h : o.p.id = id) : timeN (addTime id n o) = timeN o + n := by
  simp [addTime, h, timeN, List.count_append, List.count_replicate_self]

theorem addTime_other (id n : Nat) (o : GO) (h : o.p.id ≠ id) : addTime id n o = o := by
  simp [addTime, h]

theorem subTime_n (id : Nat) (o : GO) (h : o.p.id = id) : timeN (subTime id o) = timeN o - 1 := by
  simp [subTime, h, timeN, List.count_erase_self]

theorem subTime_other (id : Nat) (o : GO) (h : o.p.id ≠ id) : subTime id o = o := by
  simp [subTime, h]

/-- the loop's run of the effects: the object change on every object -/
theorem entE_run (id n : Nat) (g : Game) : (entE id n).run g = { g with objs := g.objs.map (addTime id n) } :=
  Ext.gen_run _ _ _ _ g

theorem endE_run (id : Nat) (g : Game) : (endE id).run g = { g with objs := g.objs.map (subTime id) } :=
  Ext.gen_run _ _ _ _ g

/-- 702.176a layer 4: not a creature while it has impending and a time counter -/
def tyImp (hasImp : GO → Bool) (base : Nat → TyV) (g : Game) (o : GO) : TyV :=
  let t := tyG base g o
  if hasImp o && decide (0 < timeN o) then { t with cre := false } else t

theorem imp_noncreature (hasImp) (base) (g : Game) (o : GO) (hi : hasImp o = true) (ht : 0 < timeN o) :
    (tyImp hasImp base g o).cre = false := by
  simp [tyImp, hi, ht]

/-- no time counter (or no impending): layer 4 is the loop's -/
theorem imp_off (hasImp) (base) (g : Game) (o : GO) (h : hasImp o = false ∨ timeN o = 0) :
    tyImp hasImp base g o = tyG base g o := by
  rcases h with h | h <;> simp [tyImp, h]

/-- other characteristics are untouched (types other than creature, subtypes) -/
theorem imp_keeps (hasImp) (base) (g : Game) (o : GO) :
    (tyImp hasImp base g o).ctype = (tyG base g o).ctype ∧ (tyImp hasImp base g o).subs = (tyG base g o).subs := by
  unfold tyImp; split <;> simp

/-- THEOREM (702.176a): after N end-step removals an object entered with N time counters (none
before) has none, so it is a creature again exactly as the loop's layer 4 says -/
def subK : Nat → Nat → GO → GO
  | 0, _, o => o
  | k + 1, id, o => subK k id (subTime id o)

theorem subK_n (id : Nat) : ∀ k (o : GO), o.p.id = id → timeN (subK k id o) = timeN o - k ∧ (subK k id o).p.id = id := by
  intro k; induction k with
  | zero => intro o h; simp [subK, h]
  | succ k ih =>
    intro o h
    have h1 : (subTime id o).p.id = id := by simp [subTime, h]
    obtain ⟨a, b⟩ := ih (subTime id o) h1
    refine ⟨?_, b⟩; simp only [subK]; rw [a, subTime_n id o h]; omega

theorem imp_countdown_loop (hasImp) (base) (g : Game) (o : GO) (n : Nat) (h0 : timeN o = 0) :
    tyImp hasImp base g (subK n o.p.id (addTime o.p.id n o)) = tyG base g (subK n o.p.id (addTime o.p.id n o)) := by
  apply imp_off; right
  have hid : (addTime o.p.id n o).p.id = o.p.id := by simp [addTime]
  rw [(subK_n o.p.id n _ hid).1, addTime_n _ _ _ rfl, h0]; simp

/-! ## R48: on the loop (hub LayerType.impE/tyG, GameSpell.impEnt in finishSpell)
The hub rule: an object recorded impending-paid (Game.ext 20) with a time counter has a layer-4
entry placed FIRST (the static ability's timestamp is the object's, 613.7a; no ruling on 702.176
says otherwise, CR text: "as long as ... it's not a creature"), so later type effects on it apply over it. -/

theorem impPaidTag_eq : impPaidTag = 20 := rfl
theorem timeN_hub (o : GO) : timeN o = o.p.ctrs.count 4 := rfl

private theorem fold_skip (o : GO) (c : TyV) (l : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)))
    (h : ∀ e ∈ l, e.1 ≠ o.p.id) :
    (l.map teOf).foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons a t ih =>
    have ha : (teOf a).id ≠ o.p.id := h a (List.mem_cons_self ..)
    simp only [List.map_cons, List.foldl_cons, ha, if_false]
    exact ih c (fun e he => h e (List.mem_cons_of_mem _ he))

/-- THEOREM (702.176a on the loop): impending paid + a time counter, no other type effect on it:
the loop's layer 4 says not a creature, with its printed card types and subtypes kept -/
theorem imp_loop_noncreature (base) (g : Game) (o : GO) (hp : impPaid g o = true) (ht : 0 < timeN o)
    (hn : ∀ e ∈ apTE g ++ g.teffs, e.1 ≠ o.p.id) (hR : rowsT g = []) (hl : l1Hit g o.p.id = false) :
    tyG base g o = { start base o with cre := false } := by
  have hi : impE base g o = [(o.p.id, true, (start base o).ctype, false, (start base o).subs, false, fun _ => false)] := by
    simp only [impE, hp, Bool.true_and]; rw [timeN_hub] at ht; simp [ht]
  rw [tyG_old_plain base g o hR hl]
  simp only [tyOld, tyD, hi, List.cons_append, List.nil_append, List.map_cons, List.foldl_cons]
  rw [fold_skip o _ _ hn]
  simp [teOf, applyT]
  try (apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_or, Nat.testBit_and]; cases Nat.testBit _ j <;> simp)

/-- the leaf's tyImp agrees with the hub on the creature bit (hasImp := impending paid) -/
theorem tyImp_hub (base) (g : Game) (o : GO) (hn : ∀ e ∈ apTE g ++ g.teffs, e.1 ≠ o.p.id) (hR : rowsT g = []) (hl : l1Hit g o.p.id = false) :
    (tyImp (impPaid g) base g o).cre = (tyG base g o).cre := by
  by_cases h : impPaid g o = true ∧ 0 < timeN o
  · rw [imp_noncreature _ _ _ _ h.1 h.2, imp_loop_noncreature base g o h.1 h.2 hn hR hl]
  · rw [imp_off]; by_cases h1 : impPaid g o = true
    · right; exact Nat.eq_zero_of_not_pos (fun ht => h ⟨h1, ht⟩)
    · left; simpa using h1

/-- THEOREM: the last time counter gone, layer 4 is the loop's old one (a creature again if printed so) -/
theorem imp_loop_creature_again (base) (g : Game) (o : GO) (h0 : timeN o = 0) (hR : rowsT g = []) (hl : l1Hit g o.p.id = false) :
    tyG base g o = tyD base ((apTE g ++ g.teffs).map teOf) g o := by
  have : impE base g o = [] := by rw [timeN_hub] at h0; simp [impE, h0]
  rw [tyG_old_plain base g o hR hl]; simp only [tyOld, this, List.nil_append]

/-- THEOREM: cast normally (no alternative cost recorded for spell i): finishSpell's impending step does nothing -/
theorem imp_cast_normally (g0 : Game) (i nm : Nat) (g : Game) (h : g0.altp.lookup i = none) : impEnt g0 i nm g = g :=
  impEnt_default _ _ _ _ (by simp [impN, h])

/-- THEOREM: impending N paid: the entering object (id g0.fresh) gets N time counters and is recorded paid -/
theorem imp_enters_with (g0 : Game) (i nm : Nat) (g : Game) (x : GO) (hx : x ∈ g.objs) (hid : x.p.id = g0.fresh)
    (hz : x.zone = .battlefield) (hN : impN g0 i nm ≠ 0) :
    ∃ y ∈ (impEnt g0 i nm g).objs, y.p.id = g0.fresh ∧ timeN y = timeN x + impN g0 i nm ∧
      [(g0.fresh : Int)] ∈ (impEnt g0 i nm g).ext impPaidTag := by
  refine ⟨impAdd g0.fresh (impN g0 i nm) x, ?_, ?_, ?_, ?_⟩
  · simp only [impEnt, hN, if_false]; exact List.mem_map_of_mem hx
  · simp [impAdd, hid, hz]
  · simp [impAdd, hid, hz, timeN, tkind, List.count_append, List.count_replicate]
  · simp [impEnt, hN, impRec]

/-- THEOREM (702.176a fourth ability, end-step removal via endE): one time counter left, endE runs,
the loop's layer 4 no longer removes creature -/
theorem imp_endstep_last (base) (g : Game) (o : GO) (h1 : timeN o = 1) (hR : rowsT g = []) (hl : l1Hit g (subTime o.p.id o).p.id = false) :
    tyG base g (subTime o.p.id o) = tyD base ((apTE g ++ g.teffs).map teOf) g (subTime o.p.id o) :=
  imp_loop_creature_again base g _ (by rw [subTime_n _ _ rfl, h1]) hR hl

end CR.Gm
