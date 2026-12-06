/-!
# GAP 12: who draws in a mandatory loop
* 104.4b (no range option, incl. normal multiplayer): the WHOLE game is a draw -> every player
* 104.4f / 801.16 (limited range of influence): players controlling an object in the loop, plus
  every player within range of any of them; they leave, the rest play on.
-/
namespace CR.LoopRange

def drawers (limited : Bool) (players : List Nat) (inLoop : Nat → Bool) (inRange : Nat → Nat → Bool) : List Nat :=
  if limited then players.filter (fun q => inLoop q || players.any (fun p => inLoop p && inRange p q))
  else players

theorem unlimited_all (ps inLoop inRange) : drawers false ps inLoop inRange = ps := rfl

/-- every loop controller draws -/
theorem loop_ctrl_draws (l ps inLoop inRange) (p : Nat) (hp : p ∈ ps) (h : inLoop p = true) :
    p ∈ drawers l ps inLoop inRange := by
  cases l <;> simp [drawers, List.mem_filter, hp, h]

/-- limited range: a player outside everyone's range who controls nothing in the loop plays on -/
theorem outsider_continues (ps inLoop inRange) (q : Nat) (h1 : inLoop q = false)
    (h2 : ∀ p ∈ ps, inLoop p = true → inRange p q = false) : q ∉ drawers true ps inLoop inRange := by
  simp only [drawers, ite_true, List.mem_filter, h1, Bool.false_or, List.any_eq_true, Bool.and_eq_true, not_and]
  intro _ ⟨p, hp, hl, hr⟩; rw [h2 p hp hl] at hr; exact Bool.false_ne_true hr
end CR.LoopRange
