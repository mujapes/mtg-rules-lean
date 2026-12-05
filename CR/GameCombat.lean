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

end CR.Gm
