/-!
# 710 flip cards
* 710.1b/710.2 alternative name/text/type/P-T only on the battlefield AND flipped
* 710.1c color and mana cost never change by flipping
* 710.4 one-way: no unflip; leaving the battlefield forgets it (new object, 400.7)
-/
namespace CR.Flip

structure Side where
  name : Nat
  text : Nat
  pt : Int × Int

structure P where
  onBf : Bool
  flipped : Bool
  cost : Nat
  color : Nat

def flip (p : P) : P := if p.onBf then { p with flipped := true } else p
def leave (p : P) : P := { p with onBf := false, flipped := false }
def side (top bot : Side) (p : P) : Side := if p.onBf && p.flipped then bot else top

theorem flip_idem (p : P) : flip (flip p) = flip p := by unfold flip; split <;> simp_all
theorem flip_keeps_cost_color (p : P) : (flip p).cost = p.cost ∧ (flip p).color = p.color := by
  unfold flip; split <;> simp
theorem off_bf_normal (t b : Side) (p : P) (h : p.onBf = false) : side t b p = t := by simp [side, h]
theorem leave_forgets (p : P) : (leave p).flipped = false := rfl
theorem flipped_alt (t b : Side) (p : P) (h : p.onBf = true) : side t b (flip p) = b := by simp [flip, side, h]
end CR.Flip
