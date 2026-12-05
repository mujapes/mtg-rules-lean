import CR.GameTarget
/-!
# Combat damage on the combined game (510.2: dealt simultaneously)

Combat damage = a list of damage primitives (who assigns what is Combat.lean's legality,
first/double strike steps are Strike.lean). 510.2 says it is all dealt at once: the
resulting damage on every object must not depend on the order we process the list.
Proved: swapping any two adjacent damage instructions gives the same objects, hence any
reordering (permutation) of a combat damage list gives the same board.
-/
namespace CR.Gm

def isDmg : Prim → Prop
  | .dmg _ _ => True
  | _ => False

theorem present_onObj (g : Game) (i : Nat) (f : GO → GO) (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone) (t : Nat) :
    present (onObj g i f) t = present g t := by
  unfold present onObj; rw [List.any_map]; congr 1; funext o
  simp only [Function.comp]; split <;> simp [(hf o).1, (hf o).2]

def dmgObjs (g : Game) (t n : Nat) : List GO :=
  if n = 0 ∨ !present g t then g.objs else
    g.objs.map fun o => if o.p.id == t && o.zone == .battlefield then { o with p := { o.p with damage := o.p.damage + n } } else o

theorem prim_dmg_objs (s : Nat) (g : Game) (t n : Nat) : (prim s g (.dmg t n)).objs = dmgObjs g t n := by
  simp only [prim, dmgObjs]; split <;> simp [onObj]

theorem prim_dmg_present (s : Nat) (g : Game) (t n u : Nat) : present (prim s g (.dmg t n)) u = present g u := by
  simp only [prim]; split
  · rfl
  · have := present_onObj g t (fun o => { o with p := { o.p with damage := o.p.damage + n } }) (fun _ => ⟨rfl, rfl⟩) u
    unfold present at this ⊢; exact this

theorem present_objs (g h : Game) (e : g.objs = h.objs) (u : Nat) : present g u = present h u := by
  unfold present; rw [e]

/-- 510.2: two damage instructions commute (on the objects). -/
theorem dmg_comm (s : Nat) (g : Game) (a n b m : Nat) :
    (prim s (prim s g (.dmg a n)) (.dmg b m)).objs = (prim s (prim s g (.dmg b m)) (.dmg a n)).objs := by
  rw [prim_dmg_objs, prim_dmg_objs]
  unfold dmgObjs
  rw [prim_dmg_present, prim_dmg_present, prim_dmg_objs, prim_dmg_objs]
  unfold dmgObjs
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> by_cases ha : present g a = true <;> by_cases hb : present g b = true <;>
    simp [hn, hm, ha, hb, List.map_map] <;>
    (intro o _; by_cases h1 : o.p.id = a <;> by_cases h2 : o.p.id = b <;>
      by_cases hz : o.zone = .battlefield <;> simp [h1, h2, hz] <;> (try omega) <;> (by_cases hab : b = a <;> simp_all <;> omega))

/-- damage on the object list alone (present + marking only read objects). -/
def D (os : List GO) (x : Nat × Nat) : List GO := dmgObjs { objs := os, pls := [] } x.1 x.2

theorem dmgObjs_objs (g : Game) (t n : Nat) : dmgObjs g t n = dmgObjs { objs := g.objs, pls := [] } t n := by
  unfold dmgObjs present; rfl

theorem D_comm (os : List GO) (x y : Nat × Nat) : D (D os x) y = D (D os y) x := by
  have h := dmg_comm 0 { objs := os, pls := [] } x.1 x.2 y.1 y.2
  rw [prim_dmg_objs, prim_dmg_objs, dmgObjs_objs, dmgObjs_objs (prim 0 _ (.dmg y.1 y.2))] at h
  rw [prim_dmg_objs, prim_dmg_objs] at h
  exact h

/-- 510.2: a whole list of combat damage, in ANY order, gives the same board. -/
theorem combat_any_order (os : List GO) (l1 l2 : List (Nat × Nat)) (hp : l1.Perm l2) :
    l1.foldl D os = l2.foldl D os :=
  hp.foldl_eq' (fun x _ y _ z => D_comm z x y) os

/-- D is exactly what the spec's damage primitive does to the objects. -/
theorem prim_is_D (s : Nat) (g : Game) (t n : Nat) : (prim s g (.dmg t n)).objs = D g.objs (t, n) := by
  rw [prim_dmg_objs, dmgObjs_objs]; rfl

end CR.Gm
