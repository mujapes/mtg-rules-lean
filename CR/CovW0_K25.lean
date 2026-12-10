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

theorem objAt_evs (h : Game) (e : List Event) (t : Nat) : objAt { h with evs := e } t = objAt h t := rfl

/-- the +1/+1 counters on the battlefield permanent t (none: 0) -/
def plusAt (g : Game) (t : Nat) : Nat := ((objAt g t).map (·.p.plus)).getD 0

def monAt (g : Game) (t : Nat) : Bool := (objAt g t).any (·.p.des.contains .monstrous)

/-- 701.37a monstrosity N, run by the machine: read the designation as it resolves; if t is not
monstrous, n +1/+1 counters and the monstrous designation -/
def monstrosityE (t n : Nat) : EffI :=
  .look (fun g => if monAt g t then 1 else 0)
    (fun b => if b = 1 then .prims t [] else .seq (.prims t [.plus t n]) (.desig t .monstrous true))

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
  simp only [EffI.run, runPrims, List.foldl, prim]
  by_cases hp : present g t = true
  · have : ¬ (n = 0 ∨ (!present g t) = true) := by simp [hp]; omega
    rw [if_neg this, objAt_onObj _ _ _ ?_, objAt_evs, objAt_onObj _ _ _ ?_]
    cases objAt g t <;> rfl
    all_goals (intro o; simp)
  · have : (n = 0 ∨ (!present g t) = true) := by simp at hp; simp [hp]
    rw [if_pos this, objAt_onObj _ _ _ ?_]
    rw [present_iff] at hp; cases ho : objAt g t <;> simp_all
    all_goals (intro o; simp)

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
  · rw [present_iff] at hp; unfold plusAt at *; rw [objAt_evs, objAt_onObj _ _ _ ?_]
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
  .gen (ringH pl c) (fun g => Ext.emit g 54 [pl, c]) (ringH_kept pl c) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)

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
end CR.CovW0_K25
