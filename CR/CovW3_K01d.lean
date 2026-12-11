import CR.CovW3_K01b
/-!
# W3 K01/K02: the end of combat step has no turn-based action (511.1); attack/block triggers happen only
# at the declarations (508.2a, 509.3f)
-/
namespace CR.CovW3_K01d
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- THEOREM (511.1, 703.4): entering the end of combat step does nothing to the game (no turn-based
action); with the advance, the active player then gets priority (CovW3_K01b.advance_enters) -/
theorem end_of_combat_no_tba (R : Rules) (X : RCtx) (p : TurnPos) (s : WG) (h : p.step = .endCombat) :
    entW0 R X p s = s := by
  simp [entW0, h, enterP, enter, dnEnter, loreG, tbaG]

/-- THEOREM (508.2a, 509.3f, 508.4): only the attack and block declarations log declaration events:
every other move (casting, resolving, the check, damage, ... and taking in creatures put onto the
battlefield attacking or blocking) logs none, so an ability that triggers on attacking or blocking
triggers only at the declaration, on the creature as it is then -/
theorem decl_only (m : CMove) (s0 s1 : CC)
    (hm : ∀ ap as, m ≠ .attackAt ap as) (ht : ∀ ap as, m ≠ .t (.attack ap as)) (hb : ∀ dp B, m ≠ .block dp B) :
    declEvs m s0 s1 = [] := by
  cases m with
  | t t => cases t with
    | attack ap as => exact absurd rfl (ht ap as)
    | _ => rfl
  | attackAt ap as => exact absurd rfl (hm ap as)
  | block dp B => exact absurd rfl (hb dp B)
  | _ => rfl

end CR.CovW3_K01d
