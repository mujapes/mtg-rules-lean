import CR.DmgLoop
/-!
# 614.7 / 614.7a: no event, nothing to replace (R24 hub 4)

R24 hub edit (DmgLoop.primRD, the loop's instruction path through replacement effects): an
instruction whose amount is 0 (`nullP`: 0 damage, 0 life, 0 counters, 0 healed) is no event
(120.8, 119.9) and does not enter the replacement loop at all. Before R24 a replacement effect
whose test matched such an instruction could rewrite it into a real one (e.g. "+1 damage" on a
0-damage instruction, or a redirection).
* 614.7a  a source that would deal 0 damage deals none: no replacement effect (increase,
          redirection) changes that, whatever effects exist (zero_damage_nothing,
          zero_player_nothing)
* 614.7   generally: for any null instruction, any replacement set, nothing happens (null_nothing)
* every other instruction goes through the replacement loop exactly as before (nonnull_same)
-/
namespace CR.ReplaceNull
open CR CR.Gm

theorem null_nothing (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) (h : nullP q = true) :
    primRD sp pick rs src g q = g := by
  simp [primRD, h]

theorem zero_damage_nothing (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (t : Nat) :
    primRD sp pick rs src g (.dmg t 0) = g := null_nothing sp pick rs src g _ rfl

theorem zero_player_nothing (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (pl : Nat) (cmb : Bool) :
    primRD sp pick rs src g (.dmgPl pl 0 cmb) = g := null_nothing sp pick rs src g _ rfl

theorem zero_life_nothing (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (pl : Nat) :
    primRD sp pick rs src g (.life pl 0) = g := null_nothing sp pick rs src g _ rfl

theorem zero_counters_nothing (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (t : Nat) :
    primRD sp pick rs src g (.plus t 0) = g := null_nothing sp pick rs src g _ rfl

/-- every real instruction: the replacement loop as before (the event that comes out is dealt) -/
theorem nonnull_same (sp pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q q' : Prim) (h : nullP q = false)
    (hr : (replace pick rs q).1 = some q') : primRD sp pick rs src g q = primD sp src (wbG (replTrace pick rs q) g) q' := by
  unfold primRD; rw [if_neg (by simp [h]), hr]

/-- damage of n > 0 is never null -/
theorem pos_not_null (t n : Nat) (h : n ≠ 0) : nullP (.dmg t n) = false := by simp [nullP, h]

end CR.ReplaceNull
