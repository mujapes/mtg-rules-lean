import CR.ReplGame
import CR.GameValidP3
import CR.ExtStore
/-!
# W0 K25: keyword actions on the game machine (no hub edit)

Each keyword action is run by the machine's own effect primitives (GameEff.prim, EffI.run); the
theorems state the rule's outcome for every game state.
-/
namespace CR.CovW0_K25
open CR CR.Gm CR.GameValid

/-- the life total of seat pl as stored (0 if no such seat) -/
def lifeAt (g : Game) (pl : Nat) : Int := (g.pls[pl]?.map (·.life)).getD 0

/-- THEOREM (701.10d): doubling a live player's life total is a gain or loss of exactly its current
value, so the new total is twice the old one, logged as one life-change event -/
theorem double_life (src : Nat) (g : Game) (pl : Nat) (hl : liveP g pl = true) :
    lifeAt (prim src g (.life pl (lifeAt g pl))) pl = 2 * lifeAt g pl ∧
    (lifeAt g pl ≠ 0 → (prim src g (.life pl (lifeAt g pl))).evs = g.evs ++ [.lifeChg pl (lifeAt g pl)]) := by
  by_cases h0 : lifeAt g pl = 0
  · simp [prim, h0]
  · simp only [prim, h0, hl, false_or, Bool.not_true, Bool.false_eq_true, ite_false]
    refine ⟨?_, fun _ => by first | rfl | trivial⟩
    have hp : (g.pls[pl]?).isSome := by
      unfold liveP at hl; cases h : g.pls[pl]? <;> simp_all
    unfold lifeAt at *; simp only [setLife, List.getElem?_modify]
    cases h : g.pls[pl]? <;> simp_all; omega


/-- the battlefield object with id t, as the machine's effects find it -/
def objAt (g : Game) (t : Nat) : Option GO := g.objs.find? fun o => o.p.id == t && o.zone == .battlefield

theorem find_onObj (l : List GO) (t : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (l.map fun o => if o.p.id == t && o.zone == .battlefield then f o else o).find?
      (fun o => o.p.id == t && o.zone == .battlefield) =
    (l.find? fun o => o.p.id == t && o.zone == .battlefield).map f := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    by_cases h : (o.p.id == t && o.zone == .battlefield) = true
    · have h2 : ((f o).p.id == t && (f o).zone == .battlefield) = true := by rw [(hf o).1, (hf o).2]; exact h
      simp only [List.map_cons, h, if_true, List.find?_cons, h2]; rfl
    · simp only [Bool.not_eq_true] at h
      simp only [List.map_cons, h, List.find?_cons, ih, Bool.false_eq_true, ite_false]

theorem objAt_onObj (g : Game) (t : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    objAt (onObj g t f) t = (objAt g t).map f := find_onObj g.objs t f hf

theorem ctrsAt_eq (g : Game) (t k : Nat) : ctrsAt g t k = ((objAt g t).map fun o => o.p.ctrs.count k).getD 0 := rfl

theorem present_iff (g : Game) (t : Nat) : present g t = (objAt g t).isSome := by
  unfold present objAt; apply Bool.eq_iff_iff.mpr; simp [List.find?_isSome]

/-- THEOREM (701.10e): doubling the counters of kind k on a permanent gives it as many more as it
has, so it ends with twice the number; with none, nothing happens -/
theorem double_ctrs (src : Nat) (g : Game) (t k : Nat) :
    ctrsAt (prim src g (.ctr t k (ctrsAt g t k))) t k = 2 * ctrsAt g t k := by
  simp only [prim]
  split
  · rename_i h; rcases h with h | h
    · omega
    · rw [present_iff] at h; simp only [ctrsAt_eq]; cases ho : objAt g t <;> simp_all
  · change ctrsAt (onObj g t (fun o => { o with p := addC k (ctrsAt g t k) o.p })) t k = _
    generalize hn : ctrsAt g t k = n
    rw [ctrsAt_eq, objAt_onObj g t (fun o => { o with p := addC k n o.p }) (fun o => ⟨rfl, rfl⟩)]
    rw [ctrsAt_eq] at hn; subst hn
    cases ho : objAt g t <;> simp [addC, List.count_replicate]; omega

@[simp] theorem objAt_stampSpecialCounter (g : Game) (id t : Nat) (kind : SpecialCounterKind) :
    objAt (stampSpecialCounter g id kind) t = objAt g t := rfl

theorem objAt_evs (h : Game) (e : List Event) (t : Nat) : objAt { h with evs := e } t = objAt h t := rfl

/-- the +1/+1 counters on the battlefield permanent t (none: 0) -/
def plusAt (g : Game) (t : Nat) : Nat := ((objAt g t).map (·.p.plus)).getD 0

def monAt (g : Game) (t : Nat) : Bool := (objAt g t).any (·.p.des.contains .monstrous)

/-- 701.37c: the original choice of X belongs to the battlefield identity,
independent of replacement effects on the counters. -/
def monstrousTag : Nat := 117

def monstrousEvent (id value : Nat) : Event :=
  .ext monstrousTag [id, value]

def monstrosityValue (g : Game) (id : Nat) : Option Nat :=
  (((g.ext monstrousTag).filter (·.head? == some (id : Int))).getLast?).map
    (fun row => (row.getD 1 0).toNat)

def rememberMonstrosity (id value : Nat) (g : Game) : Game :=
  if monAt g id then
    { g with
      ext := fun tag => if tag = monstrousTag then g.ext tag ++ [[(id : Int), value]] else g.ext tag
      evs := g.evs ++ [monstrousEvent id value] }
  else g

private theorem rememberMonstrosity_book (id value : Nat) : BookOnly (rememberMonstrosity id value) := by
  intro g
  unfold rememberMonstrosity
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

theorem rememberMonstrosity_objAt (g : Game) (id value other : Nat) :
    objAt (rememberMonstrosity id value g) other = objAt g other := by
  unfold rememberMonstrosity
  split <;> rfl

theorem rememberMonstrosity_value (g : Game) (id value : Nat) (marked : monAt g id = true) :
    monstrosityValue (rememberMonstrosity id value g) id = some value ∧
      (rememberMonstrosity id value g).evs = g.evs ++ [monstrousEvent id value] := by
  simp [rememberMonstrosity, marked, monstrosityValue, List.filter_append]

/-- Linked effects can read the recorded value, including from the old
identity after that object has left. A new identity has its own entry. -/
def withMonstrosityValue (id : Nat) (effect : Nat → EffI) : EffI :=
  ReplGame.lookL (fun g => (monstrosityValue g id).toList) fun
    | value :: _ => effect value
    | [] => .prims 0 []

/-- 701.37a monstrosity N, run by the machine: read the designation as it resolves; if t is not
monstrous, n +1/+1 counters and the monstrous designation -/
def monstrosityE (t n : Nat) : EffI :=
  .look (fun g => if monAt g t then 1 else 0)
    (fun b => if b = 1 then .prims t [] else
      .seq (.prims t [.plus t n])
        (.seq (.desig t .monstrous true) (.book (rememberMonstrosity t n) (rememberMonstrosity_book t n))))

/-- THEOREM (701.37a): a permanent that is already monstrous gets nothing -/
theorem monstrosity_monstrous (t n : Nat) (g : Game) (h : monAt g t = true) :
    (monstrosityE t n).run g = g := by
  simp [monstrosityE, EffI.run, h, runPrims]

/-- THEOREM (701.37a): a permanent that is not monstrous gets exactly n more +1/+1 counters and
becomes monstrous -/
theorem monstrosity_not (t n : Nat) (g : Game) (h : monAt g t = false) (hn : 0 < n) :
    objAt ((monstrosityE t n).run g) t =
      (objAt g t).map (fun o => { o with p := desF .monstrous true { o.p with plus := o.p.plus + n } }) := by
  simp only [monstrosityE, EffI.run, h, Bool.false_eq_true, ite_false]
  rw [if_neg (by decide : ¬ (0:Nat) = 1)]
  simp only [EffI.run, rememberMonstrosity_objAt, runPrims, List.foldl, prim]
  by_cases hp : present g t = true
  · have : ¬ (n = 0 ∨ (!present g t) = true) := by simp [hp]; omega
    rw [if_neg this, objAt_onObj _ _ _ ?_, objAt_stampSpecialCounter, objAt_evs, objAt_onObj _ _ _ ?_]
    cases objAt g t <;> rfl
    all_goals (intro o; simp)
  · have : (n = 0 ∨ (!present g t) = true) := by simp at hp; simp [hp]
    rw [if_pos this, objAt_onObj _ _ _ ?_]
    rw [present_iff] at hp; cases ho : objAt g t <;> simp_all
    all_goals (intro o; simp)

theorem monstrosity_records (t n : Nat) (g : Game) (notMonstrous : monAt g t = false)
    (before : present g t = true) :
    monstrosityValue ((monstrosityE t n).run g) t = some n := by
  let after := (EffI.desig t .monstrous true).run ((EffI.prims t [.plus t n]).run g)
  have run : (monstrosityE t n).run g = rememberMonstrosity t n after := by
    simp [monstrosityE, EffI.run, notMonstrous, after]
  have outcome : objAt after t =
      (objAt g t).map (fun o => { o with p := desF .monstrous true { o.p with plus := o.p.plus + n } }) := by
    by_cases zero : n = 0
    · subst n
      simp only [after, EffI.run, runPrims, List.foldl, prim, eq_self, true_or, ite_true, Nat.add_zero]
      rw [objAt_onObj _ _ _ (by intro o; simp)]
    · have shape := monstrosity_not t n g notMonstrous (Nat.pos_of_ne_zero zero)
      rwa [run, rememberMonstrosity_objAt] at shape
  have marked : monAt after t = true := by
    simp only [monAt, outcome]
    rw [present_iff] at before
    cases h : objAt g t with
    | none => simp [h] at before
    | some object => simp [h, desF]; split <;> simp_all
  rw [run]
  exact (rememberMonstrosity_value after t n marked).1

theorem withMonstrosityValue_run (id : Nat) (effect : Nat → EffI) (g : Game)
    (recorded : monstrosityValue g id = some n) :
    (withMonstrosityValue id effect).run g = (effect n).run g := by
  simp [withMonstrosityValue, ReplGame.lookL_run, recorded]

/-- 701.46a adapt N, run by the machine: n +1/+1 counters only if t has none as it resolves -/
def adaptE (t n : Nat) : EffI :=
  .look (fun g => plusAt g t) (fun c => if c = 0 then .prims t [.plus t n] else .prims t [])

/-- THEOREM (701.46a): a permanent with a +1/+1 counter gets nothing -/
theorem adapt_has (t n : Nat) (g : Game) (h : plusAt g t ≠ 0) : (adaptE t n).run g = g := by
  simp [adaptE, EffI.run, h, runPrims]

/-- THEOREM (701.46a): a permanent with no +1/+1 counters ends with exactly n -/
theorem adapt_none (t n : Nat) (g : Game) (h : plusAt g t = 0) (hp : present g t = true) :
    plusAt ((adaptE t n).run g) t = n := by
  simp only [adaptE, EffI.run, h, ite_true, runPrims, List.foldl, prim]
  split
  · rename_i hc; rcases hc with hc | hc
    · subst hc; exact h
    · simp [hp] at hc
  · rw [present_iff] at hp; unfold plusAt at *; rw [objAt_stampSpecialCounter, objAt_evs, objAt_onObj _ _ _ ?_]
    cases ho : objAt g t <;> simp_all
    all_goals (intro o; simp)

/-- THEOREM (701.12c): exchanging the life totals of two different live players: each gains or
loses the difference, so each ends with the other's previous total -/
theorem exchange_life (src : Nat) (g : Game) (p q : Nat) (hpq : p ≠ q) (hp : liveP g p = true) (hq : liveP g q = true) :
    let g' := runPrims src g [.life p (lifeAt g q - lifeAt g p), .life q (lifeAt g p - lifeAt g q)]
    lifeAt g' p = lifeAt g q ∧ lifeAt g' q = lifeAt g p := by
  have hsp : (g.pls[p]?).isSome := by unfold liveP at hp; cases h : g.pls[p]? <;> simp_all
  have hsq : (g.pls[q]?).isSome := by unfold liveP at hq; cases h : g.pls[q]? <;> simp_all
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsq
  have lp : lifeAt g p = a.life := by simp [lifeAt, ha]
  have lq : lifeAt g q = b.life := by simp [lifeAt, hb]
  simp only [runPrims, List.foldl, prim, lp, lq]
  by_cases he : b.life - a.life = 0
  · have : a.life - b.life = 0 := by omega
    simp only [he, this, true_or, ite_true]; constructor <;> simp [lifeAt, ha, hb] <;> omega
  · have : a.life - b.life ≠ 0 := by omega
    have hq' : liveP { setLife g p (b.life - a.life) with evs := g.evs ++ [.lifeChg p (b.life - a.life)] } q = true := by
      have hpq2 : ¬ p = q := hpq; simpa [liveP, setLife, List.getElem?_modify, hpq2] using hq
    simp only [he, this, false_or, hp, hq', Bool.not_true, Bool.false_eq_true, ite_false]
    constructor <;> simp [lifeAt, setLife, List.getElem?_modify, ha, hb, hpq, Ne.symm hpq] <;> omega

/-- 701.54a: the Ring tempts pl, who chooses c: c becomes pl's Ring-bearer and no other permanent pl
controls stays one; the tempting is logged (event tag 54) -/
def ringH (pl c : Nat) (_ : Game) (o : GO) : GO :=
  if o.zone == .battlefield && o.p.ctrl == pl then { o with p := desF .ringBearer (o.p.id == c) o.p } else o

theorem ringH_kept (pl c : Nat) (g : Game) : Kept (ringH pl c g) := by
  intro o; unfold ringH; split <;> simp

def ringE (pl c : Nat) : EffI :=
  .gen (ringH pl c) (fun g => Ext.emit g 54 [pl, c]) (ringH_kept pl c) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem desF_contains (d : SB.Desig) (on : Bool) (p : SB.Perm) : (desF d on p).des.contains d = on := by
  unfold desF; cases on <;> simp
  split <;> simp_all

/-- THEOREM (701.54a): after the Ring tempts pl choosing c, among the permanents pl controls exactly
c is a Ring-bearer -/
theorem ring_bearer (pl c : Nat) (g : Game) :
    ∀ o ∈ ((ringE pl c).run g).objs, o.zone = .battlefield → o.p.ctrl = pl →
      (o.p.des.contains .ringBearer = true ↔ o.p.id = c) := by
  intro o ho hz hc
  simp only [ringE, EffI.run, genRun, List.mem_map] at ho
  obtain ⟨x, _, rfl⟩ := ho
  unfold ringH at *
  by_cases hx : (x.zone == .battlefield && x.p.ctrl == pl) = true
  · simp only [hx, ite_true, desF_contains, desF_id]; simp
  · simp only [hx, Bool.false_eq_true, ite_false] at hz hc ⊢; simp_all

/-- THEOREM (701.54d): the Ring tempts pl whenever the actions complete, even if they were
impossible: the event is logged for every game state and every choice -/
theorem ring_tempts_event (pl c : Nat) (g : Game) :
    ((ringE pl c).run g).evs = g.evs ++ [.ext 54 [pl, c]] := rfl

theorem find_onObj_other (l : List GO) (t u : Nat) (f : GO → GO) (htu : u ≠ t)
    (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) :
    (l.map fun o => if o.p.id == t && o.zone == .battlefield then f o else o).find?
      (fun o => o.p.id == u && o.zone == .battlefield) =
    l.find? fun o => o.p.id == u && o.zone == .battlefield := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    by_cases h : (o.p.id == t && o.zone == .battlefield) = true
    · have hu : (o.p.id == u && o.zone == .battlefield) = false := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, Ne.symm htu]
      have hu2 : ((f o).p.id == u && (f o).zone == .battlefield) = false := by rw [(hf o).1, (hf o).2]; exact hu
      simp only [List.map_cons, h, ite_true, List.find?_cons, hu, hu2, ih]
    · simp only [Bool.not_eq_true] at h
      simp only [List.map_cons, h, Bool.false_eq_true, ite_false, List.find?_cons, ih]

theorem objAt_onObj_other (g : Game) (t u : Nat) (f : GO → GO) (htu : u ≠ t)
    (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) : objAt (onObj g t f) u = objAt g u :=
  find_onObj_other g.objs t u f htu hf

def ctrlAt (g : Game) (t : Nat) : Nat := ((objAt g t).map (·.p.ctrl)).getD 0

theorem gainCtl_ctrl (p : SB.Perm) (pl : Nat) : (gainCtl p pl).ctrl = pl := by
  unfold gainCtl; split
  · rename_i h; simpa using h
  · simp [SB.Perm.setF, removeRingBearer]

/-- 701.12: exchange control of a and b: read both controllers as it resolves; if both are there with
different controllers, each controller gains the other's permanent, else nothing happens -/
def exchCtlE (a b : Nat) : EffI :=
  .look (fun g => if present g a && present g b then 1 else 0) (fun ok =>
    .look (fun g => ctrlAt g a) (fun pa => .look (fun g => ctrlAt g b) (fun pb =>
      if ok = 1 ∧ pa ≠ pb then .seq (.control a pb) (.control b pa) else .prims a [])))

/-- THEOREM (701.12a): if the entire exchange can't be completed (one of the permanents is gone),
no part of it happens -/
theorem exch_all_or_nothing (a b : Nat) (g : Game) (h : (present g a && present g b) = false) :
    (exchCtlE a b).run g = g := by
  simp only [exchCtlE, EffI.run, h, Bool.false_eq_true, ite_false]
  rw [if_neg (fun h => absurd h.1 (by decide))]; rfl

private theorem phased_after_gain (g : Game) (id player target : Nat) :
    phasedEffectTarget (onObj g id (fun o => { o with p := gainCtl { o.p with bctl := some (baseCtl o) } player })) target =
      phasedEffectTarget g target := by
  unfold phasedEffectTarget onObj
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro o _
  simp only [Function.comp_apply]
  split <;> simp

/-- THEOREM (701.12b): permanents of different (live) controllers swap controllers; permanents of
the same controller: the exchange does nothing -/
theorem exch_control (a b : Nat) (g : Game) (ha : present g a = true) (hb : present g b = true)
    (phaseA : phasedEffectTarget g a = false) (phaseB : phasedEffectTarget g b = false) :
    (ctrlAt g a = ctrlAt g b → (exchCtlE a b).run g = g) ∧
    (ctrlAt g a ≠ ctrlAt g b → liveP g (ctrlAt g a) = true → liveP g (ctrlAt g b) = true →
      ctrlAt ((exchCtlE a b).run g) a = ctrlAt g b ∧ ctrlAt ((exchCtlE a b).run g) b = ctrlAt g a) := by
  constructor
  · intro he; simp [exchCtlE, EffI.run, ha, hb, he, runPrims]
  · intro hne hla hlb
    have hab : b ≠ a := by intro h; subst h; exact hne rfl
    simp only [exchCtlE, EffI.run, ha, hb, Bool.and_self, ite_true]
    rw [if_pos (by simp [hne])]
    simp only [EffI.run]
    simp only [hlb, phaseA, Bool.true_eq_false, Bool.false_eq_true, or_self, ite_false]
    have phaseAfter : phasedEffectTarget
        ({ onObj g a (fun o => { o with p := gainCtl { o.p with bctl := some (baseCtl o) } (ctrlAt g b) }) with
          ctleffs := g.ctleffs ++ [(a, ctrlAt g b, .game)] }) b = false := by
      change phasedEffectTarget (onObj g a _) b = false
      rw [phased_after_gain, phaseB]
    have liveAfter : liveP
        ({ onObj g a (fun o => { o with p := gainCtl { o.p with bctl := some (baseCtl o) } (ctrlAt g b) }) with
          ctleffs := g.ctleffs ++ [(a, ctrlAt g b, .game)] }) (ctrlAt g a) = true := hla
    simp only [liveAfter, phaseAfter, Bool.true_eq_false, Bool.false_eq_true, or_self, ite_false]
    have hpa := (present_iff g a).symm.trans ha
    have hpb := (present_iff g b).symm.trans hb
    constructor
    · change ctrlAt (onObj (onObj g a _) b _) a = _
      unfold ctrlAt
      rw [objAt_onObj_other _ _ _ _ (Ne.symm hab) ?_, objAt_onObj _ _ _ ?_]
      cases h : objAt g a <;> simp_all [gainCtl_ctrl]
      all_goals (intro o; exact ⟨by simp, rfl⟩)
    · change ctrlAt (onObj (onObj g a _) b _) b = _
      unfold ctrlAt
      rw [objAt_onObj _ _ _ ?_, objAt_onObj_other _ _ _ _ hab ?_]
      cases h : objAt g b <;> simp_all [gainCtl_ctrl]
      all_goals (intro o; exact ⟨by simp, rfl⟩)

/-- 701.3d unattach t: it stays on the battlefield but is attached to nothing (generic effect) -/
def unattachH (t : Nat) (_ : Game) (o : GO) : GO :=
  if o.p.id == t && o.zone == .battlefield then { o with p := { o.p with attached := none, attachedPl := none } } else o

def unattachE (t : Nat) : EffI :=
  .gen (unattachH t) (fun g => g) (fun _ o => by unfold unattachH; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THEOREM (701.3d): after "unattach t", t is still on the battlefield (same object) and is attached
to no object and no player; every other object is unchanged -/
theorem unattach_spec (t : Nat) (g : Game) :
    objAt ((unattachE t).run g) t = (objAt g t).map (fun o => { o with p := { o.p with attached := none, attachedPl := none } }) ∧
    ∀ u, u ≠ t → objAt ((unattachE t).run g) u = objAt g u := by
  constructor
  · exact objAt_onObj g t _ (fun o => ⟨rfl, rfl⟩)
  · intro u hu; exact objAt_onObj_other g t u _ hu (fun o => ⟨rfl, rfl⟩)
end CR.CovW0_K25
