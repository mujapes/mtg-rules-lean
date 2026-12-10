import CR.DmgLoop
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: 614.7a on the real damage/replacement path (primRD: replacement loop, then dealing)

`zero_unreplaced`: an instruction to deal 0 damage (to a permanent or a player, combat or not) is
not an event: whatever replacement effects are in force and however they are chosen, the game is
unchanged (no damage, no event; a replacement that would increase it never applies).
-/
namespace CR.KwR110e
open CR CR.Gm

theorem zero_unreplaced (sp : SB.Perm) (pick : List (Rep Prim) → Prim → Nat) (rs : List (Rep Prim)) (src : Nat)
    (g : Game) (q : Prim) (hq : q = .dmg t 0 ∨ q = .dmgPl pl 0 cmb) : primRD sp pick rs src g q = g := by
  unfold primRD; rcases hq with rfl | rfl <;> simp [nullP]
end CR.KwR110e
