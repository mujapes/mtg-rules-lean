/-!
# GAP 2: 613.6 lock vs 613.8c re-evaluation — they govern different things
613.6 fixes WHICH objects a multi-layer effect applies to: chosen when it first applies, then reused
in every later layer, even if its source loses the ability meanwhile. 613.8c re-evaluates only
ORDER (dependency) among effects not yet applied. So: lock the affected set; re-evaluate order.
Model: a state is a list of objects (Nat → C via index); an effect = selector + per-layer parts.
-/
namespace CR.Lock

structure MEff (C : Type) where
  sel : List C → List Nat          -- affected indices, judged on the state at first application
  parts : List (C → C)             -- one part per applicable layer, in layer order

def applyAt {C} (ids : List Nat) (f : C → C) (st : List C) : List C :=
  st.mapIdx (fun i c => if ids.contains i then f c else c)

/-- 613.6: the set is computed ONCE (on the state when the first part applies) and reused -/
def run {C} (e : MEff C) (st : List C) : List C :=
  let ids := e.sel st
  e.parts.foldl (fun s f => applyAt ids f s) st

/-- contrast: re-selecting at each layer (what 613.6 forbids) -/
def runReselect {C} (e : MEff C) (st : List C) : List C :=
  e.parts.foldl (fun s f => applyAt (e.sel s) f s) st

theorem applyAt_out {C} (ids : List Nat) (f : C → C) (st : List C) (i : Nat) (h : ids.contains i = false) :
    (applyAt ids f st)[i]? = st[i]? := by
  simp only [applyAt, List.getElem?_mapIdx]; have h' : i ∉ ids := by simpa using h
  cases st[i]? <;> simp_all

theorem fold_out {C} (ids : List Nat) (i : Nat) (h : ids.contains i = false) :
    ∀ (ps : List (C → C)) (st : List C), (ps.foldl (fun s f => applyAt ids f s) st)[i]? = st[i]?
  | [], _ => rfl
  | f :: fs, st => by simp only [List.foldl_cons]; rw [fold_out ids i h fs, applyAt_out ids f st i h]

/-- an object outside the locked set is never touched by any part -/
theorem outside_untouched {C} (e : MEff C) (st : List C) (i : Nat) (h : (e.sel st).contains i = false) :
    (run e st)[i]? = st[i]? := fold_out _ i h _ _

/-- example: "creatures get +1/+0" selects creatures at first application (C = (isCreature, power)) -/
def ex : MEff (Bool × Nat) :=
  { sel := fun st => (List.range st.length).filter (fun i => (st[i]?.map (·.1)).getD false),
    parts := [fun c => c, fun c => (c.1, c.2 + 1)] }
def st0 : List (Bool × Nat) := [(true, 1), (false, 1)]
example : run ex st0 = [(true, 2), (false, 1)] := by decide
end CR.Lock
