import CR.SBAP3
/-!
# 303.7, 303.7a, 704.5z: one Role per player per permanent (R36; new SBA on the loop)

* 303.7 "Some Aura enchantments also have the subtype 'Role.'" Card data: SB.Perm.role (R36).
* 303.7a / 704.5z "If a permanent has more than one Role controlled by the same player attached to it, each
  of those Roles except the one with the most recent timestamp is put into its owner's graveyard."
Since R36 SB.dies (the loop's 704.3 check, Aura branch) puts a Role into the graveyard when another Role
with the same controller is attached to the same permanent with a later timestamp (Perm.ts, 613.7e: a new
timestamp on attaching). Equal timestamps (not produced by 613.7, which gives distinct ones) are broken by
object id, the later object being newer (OWN CALL, HOLES-FILLED R36).
-/
namespace CR.RoleSBA
open CR CR.SB

/-- 704.5z: o is a Role attached to t and a newer Role of the same player is attached to t too -/
def roleOut (g : G) (o : Perm) (t : Nat) : Bool :=
  o.role && g.bf.any fun x => x.id != o.id && x.role && x.aura && x.attached == some t && x.ctrl == o.ctrl &&
    (decide (o.ts < x.ts) || (o.ts == x.ts && decide (o.id < x.id)))

/-- THEOREM (303.7a/704.5z): an attached Role with a newer Role of the same player on the same permanent dies
in the SBA check -/
theorem older_role_dies (g : G) (o : Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hr : roleOut g o t = true) : dies g o = true := by
  unfold roleOut at hr
  unfold dies; simp only [ha, hat] at *
  simp_all

/-- THEOREM (704.5z): a newer Role of the same player on the same permanent makes the older one go -/
theorem newer_role_kills (g : G) (o x : Perm) (t : Nat) (ha : o.aura = true) (hat : o.attached = some t)
    (hr : o.role = true) (hx : x ∈ g.bf) (hid : x.id ≠ o.id) (hxr : x.role = true) (hxa : x.aura = true)
    (hxt : x.attached = some t) (hc : x.ctrl = o.ctrl) (hts : o.ts < x.ts) : dies g o = true :=
  older_role_dies g o t ha hat (by
    unfold roleOut; simp only [hr, Bool.true_and, List.any_eq_true]
    exact ⟨x, hx, by simp [hid, hxr, hxa, hxt, hc, hts]⟩)

/-- THEOREM (704.5z "except the one with the most recent timestamp"): the newest Role of its controller on
a permanent is not put away by this rule -/
theorem newest_stays (g : G) (o : Perm) (t : Nat)
    (h : ∀ x ∈ g.bf, x.id ≠ o.id → x.role = true → x.aura = true → x.attached = some t → x.ctrl = o.ctrl →
      x.ts < o.ts ∨ (x.ts = o.ts ∧ x.id < o.id)) : roleOut g o t = false := by
  unfold roleOut
  cases hr : o.role
  · rfl
  · simp only [Bool.true_and, List.any_eq_false]
    intro x hx
    by_cases hid : x.id = o.id
    · simp [hid]
    by_cases hxr : x.role = true
    · by_cases hxa : x.aura = true
      · by_cases hxt : x.attached = some t
        · by_cases hc : x.ctrl = o.ctrl
          · rcases h x hx hid hxr hxa hxt hc with h1 | ⟨h1, h2⟩
            · simp [hxr, hxa, hxt, hc]; omega
            · simp [hxr, hxa, hxt, hc]; omega
          · simp [hc]
        · simp [hxt]
      · simp [hxa]
    · simp [hxr]

/-- THEOREM (303.7a "controlled by the same player"): Roles of different players on one permanent do not
put each other away -/
theorem other_players_roles (g : G) (o : Perm) (t : Nat)
    (h : ∀ x ∈ g.bf, x.id ≠ o.id → x.role = true → x.attached = some t → x.ctrl ≠ o.ctrl) :
    roleOut g o t = false := by
  unfold roleOut
  cases hr : o.role
  · rfl
  · simp only [Bool.true_and, List.any_eq_false]
    intro x hx
    by_cases hid : x.id = o.id
    · simp [hid]
    by_cases hxr : x.role = true
    · by_cases hxt : x.attached = some t
      · simp [h x hx hid hxr hxt]
      · simp [hxt]
    · simp [hxr]

/-- THEOREM (704.3): the SBA check fires while such an older Role is on the battlefield -/
theorem check_applies (g : G) (o : Perm) (t : Nat) (ho : o ∈ g.bf) (ha : o.aura = true)
    (hat : o.attached = some t) (hr : roleOut g o t = true) : applies g = true := by
  unfold applies
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact Or.inl (Or.inr ⟨o, ho, older_role_dies g o t ha hat hr⟩)

end CR.RoleSBA
