import CR.PTLock
/-!
# 613.8 inside one P/T sublayer: static abilities applied one at a time, in dependency order

GAPS 251. `PTLock.ptK` generated every ability's effects for a sublayer from the view at the
START of that sublayer and applied them in timestamp order. Here, inside each sublayer L, the
static abilities on the battlefield are applied ONE INSTANCE AT A TIME (instance = a source
object on the battlefield + one of its static abilities), and after each application the
remaining instances are re-evaluated on the partial result (613.8c):

* `outI`  : the instance's output on the current partial result (or its 613.6 locked output,
            if it already applied in an earlier sublayer, via `PTLock.firstHit`);
* `applyI`: the partial result with the instance's layer-L effects applied;
* `depI`  : 613.8a, a depends on b when applying b changes WHETHER a yields layer-L effects or
            WHICH objects they apply to;
* `schedD`: 613.8b, among the pending instances the ready ones go first, by timestamp; with
            none ready, the earliest instance inside a dependency loop goes (as in
            `Depend.lean`: `ready` / `reach` / `inLoop`); fuel = number of instances.

Stated approximations:
* 613.8a also counts a change of WHAT an effect does; outputs are functions and cannot be
  compared, so `depI` compares only existence + affected object ids.
* 613.6 locking for later sublayers uses the views at the START of the earlier sublayers
  (as `ptK` does), not the exact partial result at the moment the instance applied.
* Self-CDAs off the battlefield (`cdaZ`) and resolved effects (`live ds`) of sublayer L are
  applied first, in timestamp order (via `chars`), before the static instances of L.

THEOREMS: `ptD_idem` (no hypothesis on abilities), `wgD`, `ptD_nil` (no static abilities:
same as `ptK`), and the witness `dep_order` (5/3, not the timestamp-order 4/2).
-/
namespace CR.PTDepend
open CR CR.Gm CR.PTStatic CR.PTLayered CR.PTLock

abbrev Res := GO → Int × Int
abbrev Out := List (Nat × Layer × (Int × Int → Int × Int))

deriving instance DecidableEq for GO

/-- the table of `r` on the game's objects (data, computed once) -/
def tab (E : Game) (r : Res) : List (GO × (Int × Int)) := E.objs.map fun o => (o, r o)

/-- read `r` from a table, falling back to `r` itself -/
def look (t : List (GO × (Int × Int))) (r : Res) (o : GO) : Int × Int :=
  match t.find? (·.1 == o) with
  | some p => p.2
  | none => r o

/-- evaluation sharing only: tabulate `r` on the game's objects once. `Fn` boxes the function:
the compiler eta-expands any definition whose type is a function (a `Res`-valued `memo` would
rebuild its table on every call, and the nested sublayers then blow up exponentially); a
structure value is not expanded, so the table built by `mk` is shared. `memo_eq`: it IS `r`. -/
structure Fn where
  f : Res

@[noinline] def mk (E : Game) (r : Res) : Fn := ⟨look (tab E r) r⟩

@[macro_inline] def memo (E : Game) (r : Res) : Res := (mk E r).f

theorem memo_eq (E : Game) (r : Res) : memo E r = r := by
  funext o; simp only [memo, mk, look, tab]; split
  · rename_i p h
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [List.mem_map] at h2; obtain ⟨x, _, rfl⟩ := h2
    simp at h1; subst h1; rfl
  · rfl

/-- an ability instance: index (identity), source object, ability -/
structure Inst where
  k   : Nat
  src : GO
  s   : Sab

def number : Nat → List (GO × Sab) → List Inst
  | _, [] => []
  | n, (src, s) :: xs => ⟨n, src, s⟩ :: number (n+1) xs

/-- the static-ability instances: every (battlefield source, its static ability) -/
def insts (sab : Nat → List Sab) (E : Game) : List Inst :=
  number 0 ((E.objs.filter onBf).flatMap fun src => (sab src.p.name).map fun s => (src, s))

/-- the instance's layer-L output on partial result `r`; `rs` = views of the EARLIER sublayers
(613.6: an ability that already applied there keeps that output) -/
def outI (E : Game) (L : Layer) (rs : List (Layer × Res)) (r : Res) (a : Inst) : Out :=
  let h := firstHit E a.s a.src rs
  (if h.isEmpty then a.s (withPT E r) (srcAt r a.src) else h).filter (·.2.1 == L)

/-- apply the instance's layer-L effects to `r` (per object id, in listed order) -/
def applyI (E : Game) (L : Layer) (rs : List (Layer × Res)) (r : Res) (a : Inst) : Res := fun o =>
  ((outI E L rs r a).filter (·.1 == o.p.id)).foldl (fun c e => e.2.2 c) (r o)

/-- 613.8a (existence + affected objects): applying b changes whether / to what a applies -/
def depI (E : Game) (L : Layer) (rs : List (Layer × Res)) (r : Res) (a b : Inst) : Bool :=
  (outI E L rs (applyI E L rs r b) a).map (·.1) != (outI E L rs r a).map (·.1)

section sched
variable (dep : Inst → Inst → Bool) (ps : List Inst)

/-- 613.8b: a depends on no other pending instance -/
def readyI (a : Inst) : Bool := !(ps.any fun b => b.k != a.k && dep a b)

/-- a reaches f through dependency among the pending instances in at most n steps -/
def reachI : Nat → Inst → Inst → Bool
  | 0, _, _ => false
  | n+1, a, f => ps.any fun b => b.k != a.k && dep a b && (b.k == f.k || reachI n b f)

def inLoopI (a : Inst) : Bool := reachI dep ps ps.length a a

/-- 0 = ready, 1 = in a dependency loop, 2 = waits on a loop -/
def rankI (a : Inst) : Nat :=
  if readyI dep ps a then 0 else if inLoopI dep ps a then 1 else 2

/-- the order key: rank, then timestamp, then position -/
def keyLt (a b : Inst) : Bool :=
  decide (rankI dep ps a < rankI dep ps b) ||
  (rankI dep ps a == rankI dep ps b &&
    (decide (a.src.p.ts < b.src.p.ts) || (a.src.p.ts == b.src.p.ts && decide (a.k < b.k))))

def pick : List Inst → Option Inst
  | [] => none
  | a :: as => some (as.foldl (fun m b => if keyLt dep ps b m then b else m) a)
end sched

/-- 613.8b/c: apply the instances one at a time, re-evaluating dependency on each partial result -/
def schedD (E : Game) (L : Layer) (rs : List (Layer × Res)) : Nat → Res → List Inst → Res
  | 0, r, _ => r
  | n+1, r, ps => match pick (depI E L rs r) ps ps with
    | none => r
    | some a => schedD E L rs n (memo E (applyI E L rs r a)) (ps.filter (·.k != a.k))

/-- one sublayer: cdaZ + live effects first (timestamp order, via `chars`), then the static
instances one at a time -/
def stageD (sab : Nat → List Sab) (ds : List DEff) (E : Game) (L : Layer) (rs : List (Layer × Res))
    (r : Res) : Res :=
  let r' : Res := memo E fun o =>
    chars (r o) ((((cdaZ sab (withPT E r) ++ live ds).filter (·.2.layer == L)).filter (·.1 == o.p.id)).map (·.2))
  let is := insts sab E
  schedD E L rs is.length r' is

/-- 613.4a-d with 613.6 + 613.8; counters (613.4c) after 7c as in `rLock` -/
def rDep (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (E : Game) : Res :=
  let r0 : Res := fun o => base o.p.id
  let r1 := memo E (stageD sab ds E .ptCDA [] r0)
  let r2 := memo E (stageD sab ds E .ptSet [(.ptCDA, r0)] r1)
  let r3 := memo E (ctrAdd (memo E (stageD sab ds E .ptMod [(.ptCDA, r0), (.ptSet, r1)] r2)))
  stageD sab ds E .ptSwitch [(.ptCDA, r0), (.ptSet, r1), (.ptMod, r2)] r3

def ptD (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) : Game → GO → Nat × Int :=
  fun g o => let r := rDep base sab ds (erase g) (eraseO o); (r.1.toNat, r.2)

theorem ptD_dep (base sab ds) (q) (g : Game) (o : GO) :
    ptD base sab ds (Gm.setPT q g) (Gm.upd q g o) = ptD base sab ds g o := by
  unfold ptD; rw [erase_setPT, eraseO_upd]

/-- THEOREM (613.4 + 613.6 + 613.8, no hypothesis on abilities): recomputing twice = once -/
theorem ptD_idem (base sab ds) (g : Game) :
    Gm.setPT (ptD base sab ds) (Gm.setPT (ptD base sab ds) g) = Gm.setPT (ptD base sab ds) g :=
  idem_of_dep _ (ptD_dep base sab ds) g

def wgD (base : Nat → Int × Int) (sab : Nat → List Sab) (ds : List DEff) (g : Game) : WG :=
  { g := g, pt := ptD base sab ds, ptIdem := ptD_idem base sab ds }

/-! ## Sanity: with no static abilities, ptD = ptK -/

theorem fm_nil {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- the sublayer step when there are no static abilities: only resolved effects -/
def plain (ds : List DEff) (L : Layer) (r : Res) : Res := fun o =>
  chars (r o) ((((live ds).filter (·.2.layer == L)).filter (·.1 == o.p.id)).map (·.2))

theorem stageD_nil (ds) (E : Game) (L : Layer) (rs : List (Layer × Res)) (r : Res) :
    stageD (fun _ => []) ds E L rs r = plain ds L r := by
  funext o
  simp [stageD, plain, insts, number, schedD, cdaZ, fm_nil, memo_eq]

theorem stageK_nil (ds) (E : Game) (L : Layer) (rs : List (Layer × Res)) (r : Res) :
    stageK (fun _ => []) ds E L rs r = plain ds L r := by
  funext o
  simp [stageK, plain, effsK, lockedEffs, cdaZ, fm_nil]

/-- 613.8 refines the locked rule: with no static abilities, ptD = ptK -/
theorem ptD_nil (base ds) : ptD base (fun _ => []) ds = ptK base (fun _ => []) ds := by
  funext g o
  simp only [ptD, ptK, rDep, rLock, stageD_nil, stageK_nil, memo_eq]


/-! ## Witness: dependency order inside 7c (613.8a/b)

A 2/2 (id 0, name 7, timestamp 2) with B "this creature gets +2/+0"; an enchantment (id 1,
name 8, timestamp 1) with A "creatures with power 3 or more get +1/+1". Timestamp order
(`ptK`): A first (the 2/2 is not affected), then B: 4/2. Dependency order (`ptD`): applying B
changes what A applies to, so A depends on B, B goes first, then A: 5/3. -/
namespace Ex
def abA : Sab := fun V _ =>
  (V.objs.filter fun o => onBf o && decide (3 ≤ o.p.power)).map fun o => (o.p.id, .ptMod, fun pt => (pt.1 + 1, pt.2 + 1))
def abB : Sab := fun _ src => [(src.p.id, .ptMod, fun pt => (pt.1 + 2, pt.2))]
def sab : Nat → List Sab := fun n => if n == 7 then [abB] else if n == 8 then [abA] else []
def base : Nat → Int × Int := fun i => if i == 0 then (2, 2) else (0, 0)
def bear : GO :=
  { zone := .battlefield, p := { id := 0, ctrl := 0, tough := 2, damage := 0, dt := false,
                                  legend := false, name := 7, power := 2, ts := 2 } }
def ench : GO :=
  { zone := .battlefield, p := { id := 1, ctrl := 0, tough := 0, damage := 0, dt := false,
                                  legend := false, name := 8, power := 0, ts := 1 } }
def g0 : Game := { objs := [bear, ench], pls := [] }

/-- WITNESS: dependency order gives 5/3; timestamp order (ptK) gives 4/2 -/
theorem dep_order : ptD base sab [] g0 bear = (5, 3) ∧ ptK base sab [] g0 bear = (4, 2) := by
  native_decide
end Ex

end CR.PTDepend
