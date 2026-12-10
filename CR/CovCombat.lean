import CR.GameBlock
/-!
# R90: 508.1k, 509.1g on the game combat machine (CR.Gm `declare` / `declareB`)
-/
namespace CR.CovCombat
open CR CR.Gm

/-- 508.1k: on a legal declaration every chosen creature (an untapped creature of the active
player, 508.1a) becomes an attacking creature; nothing else does -/
theorem chosen_attack (r : Decl.Rules Nat) (fa : FA) (A : List Nat) (hc : canDeclare fa = true)
    (hl : Decl.legal r (eligible fa.fs.ps.s.g fa.fs.pos.active) A = true) :
    (declare r fa A).attackers = A ∧ (declare r fa A).declared = true := by
  simp [declare, hc, hl]

/-- 509.1g: on a legal declaration every chosen blocker becomes a blocking creature, blocking
exactly the attackers chosen for it; nothing else blocks -/
theorem chosen_block (r : Decl.Rules (Nat × Nat)) (dp : Nat) (fb : FB) (B : List (Nat × Nat))
    (hc : canBlock fb = true) (hl : Decl.legal r (eligibleB fb.fa.fs.ps.s.g dp fb.fa.attackers) B = true) :
    (declareB r dp fb B).blocks = B ∧ (declareB r dp fb B).declaredB = true ∧
      (declareB r dp fb B).fa = fb.fa := by
  simp [declareB, hc, hl]
end CR.CovCombat
