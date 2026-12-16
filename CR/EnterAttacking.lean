import CR.GameValidStack
/-!
# 508.4 creatures put onto the battlefield attacking (GAPS 300)
-/
namespace CR.EnterAttacking
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- THEOREM (508.4): a new joinAtk entry that may join (joinOK: 506.3a-c/f) makes it an attacker -/
theorem joined_attacks (s : CC) (e : Nat × Nat × Nat) (he : e ∈ s.c.ps.s.g.joinAtk.drop s.joined)
    (hb : joinOK s.c.ps.s.g s.c.ps.active e 0 s.prot = true) : e.1 ∈ (absorb s).atk := by
  by_cases hc : s.atk.contains e.1 = true
  · exact List.mem_append_left _ (List.contains_iff_mem.mp hc)
  · apply List.mem_append_right
    apply List.mem_eraseDups.mpr
    apply List.mem_map.mpr
    have eligible := joinOK_suffix s.c.ps.s.g s.c.ps.active s.joined e s.prot hb
    exact ⟨e, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr he, by simp_all⟩, rfl⟩

/-- THEOREM (508.4c): something that is not a creature on the battlefield never joins -/
theorem noncreature_never_joins (s : CC) (i : Nat) (hn : onBfId s.c.ps.s.g i = false)
    (ha : i ∉ s.atk) : i ∉ (absorb s).atk := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact ha h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    simp only [List.mem_filter, Bool.and_eq_true] at he
    simp [joinOK, hn] at he

/-- THEOREM: absorbing never removes an attacker -/
theorem absorb_keeps (s : CC) : ∀ a ∈ s.atk, a ∈ (absorb s).atk := fun _ h => List.mem_append_left _ h

/-- A creature already attacking survives the first declaration with its original target. -/
theorem first_declaration_keeps (before after : CC) (ap a : Nat) (decl : List (Nat × ATgt))
    (hfirst : before.attacksDeclared = false) (ha : a ∈ before.atk) :
    a ∈ (keepPriorAttackers (.attackAt ap decl) before after).atk ∧
      (keepPriorAttackers (.attackAt ap decl) before after).dfd a = before.dfd a := by
  have hne : before.atk ≠ [] := by intro hn; simp [hn] at ha
  simp [keepPriorAttackers, hfirst, hne, ha]

/-- A prior attacker alone adds no attack or exalted event to the declaration. -/
theorem prior_attackers_quiet (before after : CC) (ap : Nat) (decl : List (Nat × ATgt))
    (h : ∀ a ∈ after.atk, a ∈ before.atk) :
    declEvs (.attackAt ap decl) before after = [] := by
  have hempty : after.atk.filter (!before.atk.contains ·) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hm := h a (List.mem_filter.mp ha).1
    simp [hm] at ha
  simp only [declEvs, attackDeclarationEvs, hempty, declaredAttackEvs_nil, requiredAttackEvents_nil]
  have quiet : declaredPlayerAttackEvs before.c.ps.s.g ap [] after.dfd = [] := by
    simp [declaredPlayerAttackEvs, attackPlayerEvs]
  rw [quiet]
  unfold attackExertEvs
  rw [hempty]
  split <;> rfl

/-- One newly declared attacker still attacks alone when another creature joined earlier. -/
theorem one_declared_with_prior (before after : CC) (ap prior a : Nat) (decl : List (Nat × ATgt))
    (hbefore : before.atk = [prior]) (hafter : after.atk = [prior, a]) (hne : a ≠ prior) :
    declEvs (.attackAt ap decl) before after =
      attackExertEvs before after ++
        (declaredAttackEvs before.c.ps.s.g ap [a] ++ declaredPlayerAttackEvs before.c.ps.s.g ap [a] after.dfd ++
          attackedTargetEvs [a] after.dfd ++ creatureAttackEvsBy (declaringController before.c.ps.s.g ap) [a] after.dfd ++ battleDefenderEvents after [a] ++
          requiredAttackEvents before [a] ++ attacksPlayerAloneEvs [a] after.dfd) := by
  simp [declEvs, attackDeclarationEvs, hbefore, hafter, hne]

/-- Record the controller's proposed destination when the entry effect
says only that the creature enters attacking. An explicit specification
for that entry takes precedence over this choice. -/
def joinByChoice (attacker : Nat) : ATgt → EffI
  | .pl player => .joinAtk attacker 3 player
  | .pw walker => .joinAtk attacker 4 walker
  | .battle battle => .joinAtk attacker 5 battle

end CR.EnterAttacking
