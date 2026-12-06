import CR.GameDamage
import CR.Shields
/-!
# 510.1 + 510.2 + 615: combat damage is ASSIGNED unprevented, then prevention edits what is DEALT
Assignment legality (`asgOK`: power, trample 702.19b, lethal) is judged on the assigned amounts;
prevention only changes the dealt amounts (rulings: prevention does not change assignment).
Shields per target are a list keyed by target; each damage entry runs through that target's
shields in the order its owner chose (616.1). Entries for one target are processed in asg order.
-/
namespace CR.Gm.CP
open CR CR.Gm CR.Prev

abbrev Shs := List (Tgt × List Sh)

def get (m : Shs) (t : Tgt) : List Sh := ((m.find? (·.1 == t)).map (·.2)).getD []
def put (m : Shs) (t : Tgt) (l : List Sh) : Shs := (t, l) :: m.filter (·.1 != t)

/-- run every assigned entry through its target's shields -/
def prevent (u : Bool) : Shs → List (Nat × Tgt × Nat) → List (Nat × Tgt × Nat) × Shs
  | m, [] => ([], m)
  | m, (s, t, n) :: rest =>
    let r := CR.Shields.run u n (get m t)
    let q := prevent u (put m t r.2.2) rest
    ((s, t, r.1) :: q.1, q.2)

/-- dealing with prevention: assignment checked on the raw asg, results dealt from the prevented asg -/
def dealP (dp : Nat) (u : Bool) (fd : FD) (m : Shs) (asg : List (Nat × Tgt × Nat)) : FD × Shs :=
  if canDeal fd && asgOK fd.fb.fa.fs.ps.s.g fd.fb dp asg then
    let p := prevent u m asg
    ({ setG fd (damageStep fd.fb.fa.fs.ps.s.g (dealers fd.fb) p.1) with dealt := true }, p.2)
  else (fd, m)

/-- prevention keeps sources, targets and order; only amounts shrink -/
theorem prevent_shape (u m asg) : (prevent u m asg).1.map (fun e => (e.1, e.2.1)) = asg.map (fun e => (e.1, e.2.1)) := by
  induction asg generalizing m with
  | nil => rfl
  | cons e rest ih => obtain ⟨s, t, n⟩ := e; simp [prevent, ih]

theorem prevent_le (u m asg) : ((prevent u m asg).1.map (·.2.2)).sum ≤ (asg.map (·.2.2)).sum := by
  induction asg generalizing m with
  | nil => simp [prevent]
  | cons e rest ih =>
    obtain ⟨s, t, n⟩ := e; simp only [prevent, List.map_cons, List.sum_cons]
    have h1 := ih (put m t (CR.Shields.run u n (get m t)).2.2)
    have h2 := CR.Shields.conserve u n (get m t); omega

/-- no shields anywhere: combat damage is exactly as assigned -/
theorem get_put_nil (m : Shs) (t t' : Tgt) (h : ∀ x, get m x = []) : get (put m t []) t' = [] := by
  unfold get put; simp only [List.find?_cons]; split
  · simp
  · have := h t'; unfold get at this
    rw [List.find?_filter]
    have hp : (fun a : Tgt × List Sh => decide ((a.fst != t) = true ∧ (a.fst == t') = true)) = (fun x => x.fst == t') := by
      funext a; by_cases ha : a.1 = t' <;> simp_all; exact fun e => (by simp_all)
    rw [hp]; exact this

theorem prevent_none (u asg) (m : Shs) (h : ∀ x, get m x = []) : (prevent u m asg).1 = asg := by
  induction asg generalizing m with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨s, t, n⟩ := e
    simp only [prevent, h, CR.Shields.run]
    rw [ih _ (fun x => get_put_nil m t x h)]

/-- still dealt once per step -/
theorem dealP_once (dp u) (fd : FD) (m a) (h : fd.dealt = true) : dealP dp u fd m a = (fd, m) := by
  unfold dealP; rw [ite_eq_right_iff.mpr (fun h2 => absurd h2 (by simp [canDeal, h]))]; all_goals skip --; simp [canDeal, h]

/-- creates/moves no objects, like plain deal -/
theorem dealP_keeps_ids (dp u) (fd : FD) (m asg) :
    (dealP dp u fd m asg).1.fb.fa.fs.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) =
      fd.fb.fa.fs.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) := by
  unfold dealP; split
  · exact damage_step_keeps_ids _ _ _
  · rfl
end CR.Gm.CP
