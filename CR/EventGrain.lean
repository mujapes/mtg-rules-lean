/-!
# GAP 85 (700.1): one happening = one event for some readers, many for others.
Engine: emit the finest-grain events plus one grouped event; each ability declares its grain.
Theorem: a "whenever one or more" reader fires once per batch; a per-object reader fires per item.
# GAP 86 (616.1): token creation -> chooser = the player who creates the tokens (they enter
under that player's control). Source: Gatherer ruling (rulings_text.txt, token doublers): "If another
effect modifies which or how many tokens you create, you choose the order to apply those effects."
(was: controller of the creating effect; differs for "target opponent creates ...").
# GAP 87 (616.1): order-dependence is intended -> exposed as a player choice (no proof needed).
-/
namespace CR.EventGrain

inductive Grain | each | batch

def fires (g : Grain) (items : List Nat) : Nat :=
  match g, items with
  | _, [] => 0
  | .each, l => l.length
  | .batch, _ => 1

theorem batch_once : fires .batch [1, 2, 3] = 1 := rfl
theorem each_three : fires .each [1, 2, 3] = 3 := rfl
theorem none_zero (g : Grain) : fires g [] = 0 := by cases g <;> rfl

end CR.EventGrain
