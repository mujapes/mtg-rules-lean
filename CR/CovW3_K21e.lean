import CR.CovW3_K21
/-!
# W3 K21/K07: battle cry (702.91a) and the fixed set of affected objects (611.2c) on the layer-7 store

A resolved "gets +a/+b" effect is a layer-7 store row naming its object id, fixed when the effect is
created (LayerStore.mkRow reads the target on the game as it resolves). `modE_other`: such a row
changes nothing for any other object (with modE_pt: exactly a/b for its own object). Battle cry
writes one row per other attacking creature of this combat, chosen as it resolves; creatures that
attack later are not in the set (611.2c).
-/
namespace CR.CovW3_K21e
open CR CR.Gm CR.GameValid CR.KwTrigGen CR.KwTrigRes CR.CovW3_K21 CR.LayerStore CR.CovW1c_K07
open CR.PTDepend CR.PTLock CR.PTLayered CR.PTStatic

/-- THEOREM (611.2c, 613.4c): a resolved "t gets +a/+b" affects only the object it named when it was
created: every other object's layered power and toughness is unchanged -/
theorem modE_other (base : Nat → Int × Int) (t : Game → Nat) (a b : Game → Int) (eot : Bool) (g : Game) (o : GO)
    (hi : o.p.id ≠ t g) :
    ptI base (fun _ => []) ((modE t a b eot).run g) o = ptI base (fun _ => []) g o := by
  unfold ptI; rw [rDep_nil, rDep_nil, dsAll_modE]
  have ho : (modD t a b eot g).obj = t g := rfl
  have hid : (eraseO o).p.id = o.p.id := rfl
  have hne : ∀ L, on (dsAll g ++ [modD t a b eot g]) L (eraseO o).p.id = on (dsAll g) L (eraseO o).p.id := by
    intro L; rw [on_snoc, ho, hid]
    have : (t g == o.p.id) = false := by simp; exact fun h => hi h.symm
    simp [this]
  unfold layered; simp only [hne]

def fBattleCry : Nat := 223

def battleCryT : KT := { flag := fBattleCry, pat := fun _ o _ e => attackP o e }

/-- the other creatures declared as attackers in this combat (the set is fixed as the ability resolves) -/
def others (g : Game) (src : Nat) : List Nat :=
  ((sinceCombat g.evs).filterMap (fun e => match e with | .attacks a => if a != src then some a else none | _ => none)).eraseDups

/-- the store rows: +1/+0 until end of turn for each of them -/
def bcRows (g : Game) (src : Nat) : List (List Int) :=
  (others g src).map fun (a : Nat) => [(a : Int), 1, 1, 0, (g.fresh : Int), (g.cleanups : Int)]

def putRows (rows : Game → List (List Int)) (g : Game) : Game :=
  { g with ext := fun t => if t = LayerStore.tag then g.ext t ++ rows g else g.ext t }

/-- 702.91a: "each other attacking creature gets +1/+0 until end of turn" -/
def battleCryE (k : Nat × Nat) : EffI := .book (putRows (fun g => bcRows g k.1)) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- THEOREM (702.91a): battle cry triggers exactly when its creature attacks -/
theorem battleCry_iff (v : GV) (o : GO) (p : Nat) (e : Event) (x : Nat) :
    battleCryT.pat v o p e = some x ↔ e = .attacks o.p.id ∧ x = o.p.id := attackP_iff o e x

/-- THEOREM (702.91a, 611.2c): the effect writes exactly one "+1/+0 until end of turn" layer-7 row for
each other creature that attacked in this combat (as the ability resolves), and nothing else: the
objects are unchanged -/
theorem battleCry_eff (k : Nat × Nat) (g : Game) :
    ((battleCryE k).run g).ext LayerStore.tag = g.ext LayerStore.tag ++ (others g k.1).map (fun (a : Nat) => [(a : Int), 1, 1, 0, (g.fresh : Int), (g.cleanups : Int)]) ∧
    ((battleCryE k).run g).objs = g.objs := by
  refine ⟨by simp [battleCryE, EffI.run, putRows, bcRows], rfl⟩

/-- THEOREM (702.91a): the source itself is never in the set ("each OTHER attacking creature") -/
theorem battleCry_not_self (g : Game) (src : Nat) : src ∉ others g src := by
  unfold others
  intro h
  have h2 := List.mem_eraseDups.mp h
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp h2
  split at he
  · rename_i a
    split at he
    · rename_i hne; simp at he; subst he; simp at hne
    · cases he
  · cases he

end CR.CovW3_K21e
