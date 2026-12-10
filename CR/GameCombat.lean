import CR.GameEff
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

theorem dmgAt_onObj (g : Game) (i : Nat) (f : GO → GO)
    (hf : ∀ o, (f o).p.id = o.p.id ∧ (f o).zone = o.zone ∧ (f o).p.creatureOrBattle = o.p.creatureOrBattle ∧ (f o).p.pw = o.p.pw) (t : Nat) :
    dmgAt (onObj g i f) t = dmgAt g t := by
  unfold dmgAt onObj; rw [List.any_map]; congr 1; funext o
  simp only [Function.comp]; split <;> simp [(hf o).1, (hf o).2.1, (hf o).2.2.1, (hf o).2.2.2]

theorem hit_kinds (n : Nat) (p : SB.Perm) : (hit n p).creatureOrBattle = p.creatureOrBattle ∧ (hit n p).pw = p.pw := by
  unfold hit hurt; split <;> exact ⟨rfl, rfl⟩

/-- damage keeps the shield counters of an unshielded permanent at none (hurt never adds counters) -/
theorem hit_comm_un (n m : Nat) (p : SB.Perm) (h : shielded p = false) : hit m (hit n p) = hit n (hit m p) := by
  have h' : ∀ k, shielded (hurt k p) = false := fun _ => h
  rw [hit_unshielded _ _ h, hit_unshielded _ _ (h' n), hit_unshielded _ _ h, hit_unshielded _ _ (h' m), hurt_comm]

/-- the marking of one object by damage n to t -/
def F (t n : Nat) (o : GO) : GO := if o.p.id == t && o.zone == .battlefield then { o with p := hit n o.p } else o

def dmgObjs (g : Game) (t n : Nat) : List GO :=
  if n = 0 ∨ !dmgAt g t then g.objs else g.objs.map (F t n)   -- 120.1a (R34)

theorem F_comm (a n b m : Nat) (o : GO) (h : a ≠ b ∨ (o.p.id = a → shielded o.p = false)) :
    F b m (F a n o) = F a n (F b m o) := by
  unfold F
  by_cases hab : a = b
  · subst hab
    by_cases h1 : o.p.id = a <;> by_cases hz : o.zone = .battlefield <;> simp [h1, hz, hit_id]
    rcases h with h | h
    · exact absurd rfl h
    · exact hit_comm_un _ _ _ (h h1)
  · by_cases h1 : o.p.id = a <;> by_cases h2 : o.p.id = b <;> by_cases hz : o.zone = .battlefield <;>
      simp [h1, h2, hz, hit_id, hab, Ne.symm hab] <;> (try exact absurd (h1.symm.trans h2) hab)

theorem prim_dmg_objs (s : Nat) (g : Game) (t n : Nat) : (prim s g (.dmg t n)).objs = dmgObjs g t n := by
  simp only [prim, dmgObjs]; split <;> simp [onObj, F]

theorem prim_dmg_dmgAt (s : Nat) (g : Game) (t n u : Nat) : dmgAt (prim s g (.dmg t n)) u = dmgAt g u := by
  simp only [prim]; split
  · rfl
  · have := dmgAt_onObj g t (fun o => { o with p := hit n o.p }) (fun o => ⟨hit_id n o.p, rfl, (hit_kinds n o.p).1, (hit_kinds n o.p).2⟩) u
    unfold dmgAt at this ⊢; exact this

theorem dmgAt_objs (g h : Game) (e : g.objs = h.objs) (u : Nat) : dmgAt g u = dmgAt h u := by
  unfold dmgAt; rw [e]


/-- 510.2: two damage instructions commute (on the objects) unless they hit the SAME permanent and
that permanent has a shield counter (122.1c: then the first one is prevented and removes the counter;
the order matters for that permanent only) -/
theorem dmg_comm (s : Nat) (g : Game) (a n b m : Nat)
    (hab : a ≠ b ∨ ∀ o ∈ g.objs, o.p.id = a → shielded o.p = false) :
    (prim s (prim s g (.dmg a n)) (.dmg b m)).objs = (prim s (prim s g (.dmg b m)) (.dmg a n)).objs := by
  rw [prim_dmg_objs, prim_dmg_objs]
  unfold dmgObjs
  rw [prim_dmg_dmgAt, prim_dmg_dmgAt, prim_dmg_objs, prim_dmg_objs]
  unfold dmgObjs
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> by_cases ha : dmgAt g a = true <;> by_cases hb : dmgAt g b = true <;>
    simp [hn, hm, ha, hb, List.map_map] <;>
    (intro o ho; exact F_comm a n b m o (hab.imp id (fun h => h o ho)))

/-- damage on the object list alone (dmgAt + marking only read objects). -/
def D (os : List GO) (x : Nat × Nat) : List GO := dmgObjs { objs := os, pls := [] } x.1 x.2

theorem dmgObjs_objs (g : Game) (t n : Nat) : dmgObjs g t n = dmgObjs { objs := g.objs, pls := [] } t n := by
  unfold dmgObjs dmgAt; rfl

theorem D_comm (os : List GO) (x y : Nat × Nat) (hxy : x.1 ≠ y.1 ∨ ∀ o ∈ os, o.p.id = x.1 → shielded o.p = false) :
    D (D os x) y = D (D os y) x := by
  have h := dmg_comm 0 { objs := os, pls := [] } x.1 x.2 y.1 y.2 hxy
  rw [prim_dmg_objs, prim_dmg_objs, dmgObjs_objs, dmgObjs_objs (prim 0 _ (.dmg y.1 y.2))] at h
  rw [prim_dmg_objs, prim_dmg_objs] at h
  exact h

/-- 510.2: a list of combat damage in which no permanent gets two different instructions gives the
same board in ANY order (shield counters included) -/
theorem combat_any_order (os : List GO) (l1 l2 : List (Nat × Nat)) (hp : l1.Perm l2)
    (hd : ∀ x ∈ l1, ∀ y ∈ l1, x.1 = y.1 → x = y) :
    l1.foldl D os = l2.foldl D os :=
  hp.foldl_eq' (fun x hx y hy z => by
    by_cases e : x.1 = y.1
    · rw [hd x hx y hy e]
    · exact D_comm z x y (.inl e)) os

/-- D is exactly what the spec's damage primitive does to the objects. -/
theorem prim_is_D (s : Nat) (g : Game) (t n : Nat) : (prim s g (.dmg t n)).objs = D g.objs (t, n) := by
  rw [prim_dmg_objs, dmgObjs_objs]; rfl

/-! ### Boards without shield counters: any order at all (the pre-R13 statement) -/

/-- no permanent of the board has a shield counter -/
def NoSh (os : List GO) : Prop := ∀ o ∈ os, shielded o.p = false

/-- the marking of one object without shield counters (hurt only, the pre-R13 primitive) -/
def F0 (t n : Nat) (o : GO) : GO := if o.p.id == t && o.zone == .battlefield then { o with p := hurt n o.p } else o

def D0 (os : List GO) (x : Nat × Nat) : List GO :=
  if x.2 = 0 ∨ !dmgAt { objs := os, pls := [] } x.1 then os else os.map (F0 x.1 x.2)

theorem F0_comm (a n b m : Nat) (o : GO) : F0 b m (F0 a n o) = F0 a n (F0 b m o) := by
  unfold F0
  by_cases h1 : o.p.id = a <;> by_cases h2 : o.p.id = b <;> by_cases hz : o.zone = .battlefield <;>
    simp [h1, h2, hz] <;> (try simp_all [hurt_comm])

theorem D_eq_D0 (os : List GO) (x : Nat × Nat) (h : NoSh os) : D os x = D0 os x := by
  unfold D D0 dmgObjs; split
  · rfl
  · apply List.map_congr_left; intro o ho; unfold F F0; split
    · show ({ o with p := hit x.2 o.p } : GO) = { o with p := hurt x.2 o.p }; rw [hit_unshielded _ _ (h o ho)]
    · rfl

theorem NoSh_D0 (os : List GO) (x : Nat × Nat) (h : NoSh os) : NoSh (D0 os x) := by
  unfold D0; split
  · exact h
  · intro o ho; rw [List.mem_map] at ho; obtain ⟨q, hq, e⟩ := ho; subst e; unfold F0; split
    · exact h q hq
    · exact h q hq

theorem dmgAt_D0 (os : List GO) (x : Nat × Nat) (u : Nat) :
    dmgAt { objs := D0 os x, pls := [] } u = dmgAt { objs := os, pls := [] } u := by
  unfold D0; split
  · rfl
  · unfold dmgAt; simp only [List.any_map]; congr 1; funext o; simp only [Function.comp, F0]; split <;> simp_all [hurt]

theorem D0_comm (os : List GO) (x y : Nat × Nat) : D0 (D0 os x) y = D0 (D0 os y) x := by
  have ex : ∀ l z, D0 l z = if z.2 = 0 ∨ !dmgAt { objs := l, pls := [] } z.1 then l else l.map (F0 z.1 z.2) :=
    fun _ _ => rfl
  rw [ex (D0 os x), ex (D0 os y), dmgAt_D0, dmgAt_D0]
  by_cases hn : x.2 = 0 <;> by_cases hm : y.2 = 0 <;> by_cases ha : dmgAt { objs := os, pls := [] } x.1 = true <;>
    by_cases hb : dmgAt { objs := os, pls := [] } y.1 = true <;>
    simp [D0, hn, hm, ha, hb, List.map_map] <;> (try (intro o _; exact F0_comm _ _ _ _ o))

theorem foldl_D_D0 : ∀ (l : List (Nat × Nat)) (os : List GO), NoSh os → l.foldl D os = l.foldl D0 os
  | [], _, _ => rfl
  | x :: l, os, h => by
      simp only [List.foldl_cons]; rw [D_eq_D0 os x h]; exact foldl_D_D0 l _ (NoSh_D0 os x h)

/-- 510.2 on a board with no shield counter: any reordering of the combat damage gives the same board -/
theorem combat_any_order_noshield (os : List GO) (l1 l2 : List (Nat × Nat)) (hp : l1.Perm l2) (h : NoSh os) :
    l1.foldl D os = l2.foldl D os := by
  rw [foldl_D_D0 l1 os h, foldl_D_D0 l2 os h]
  exact hp.foldl_eq' (fun x _ y _ z => D0_comm z x y) os

end CR.Gm
