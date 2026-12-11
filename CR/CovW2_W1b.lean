import CR.CovW1_K09
/-!
# W2 warm-up: static prevention of a set amount per event (615.10) on the keyword-aware damage path

A static "prevent N of that damage" effect is the shield record's replacement (CovW1_K09.shRep) WITHOUT
a write-back (Game.repW is the identity: nothing depletes). Quantified over every game, source and event.
-/
namespace CR.CovW2_W1b
open CR CR.Gm CR.GameValid CR.CovW1_K09

/-- with no write-back the bookkeeping after an event is the game itself -/
theorem wbG_static (tr : List (Nat × Nat × Nat)) (g : Game) (hw : g.repW = fun _ x => x) : wbG tr g = g := by
  unfold wbG; split
  · rfl
  · have e : (fun s => if s = repTag then g.repW tr g.ext s else g.ext s) = g.ext := by
      funext s; rw [hw]; split <;> rfl
    rw [e]

/-- THEOREM (615.10): a static effect "prevent N of that damage" prevents only N in each damage event:
an event of n > N damage deals n - N with all its results, one of n ≤ N deals nothing, and since nothing
is recorded as used, the next event (at the same time or later) is reduced by N again -/
theorem static_per_event (sp : SB.Perm) (pick) (src : Nat) (g : Game) (t n a k : Nat) (hw : g.repW = fun _ x => x) :
    (0 < a → a < n → primRD sp pick [shRep t a k] src g (.dmg t n) = primD sp src g (.dmg t (n - a))) ∧
    (0 < n → n ≤ a → primRD sp pick [shRep t a k] src g (.dmg t n) = g) := by
  refine ⟨fun ha hna => ?_, fun hn hna => ?_⟩
  · rw [shield_reduces sp pick src g t n a k ha hna, wbG_static _ g hw]
  · rw [shield_absorbs sp pick src g t n a k hn hna, wbG_static _ g hw]

/-- THEOREM (701.23g, 608.2d): a player offered a choice to search (and take follow-up actions) may choose
to search even if the follow-up is illegal or impossible: the loop's choice effect with imp = true runs
the option the player picked whenever it is one of the options, possible now or not; with imp = false an
impossible pick is not honored (the first possible option, or the default, is used instead) -/
theorem search_anyway (pl k d n : Nat) (f : Game → Nat → Bool) (opts : Nat → EffI) (g : Game)
    (hp : g.picks (pl, k) < n) :
    (EffI.choose pl k true d n f opts).run g = (opts (g.picks (pl, k))).run g ∧
    (f g (g.picks (pl, k)) = false → (EffI.choose pl k false d n f opts).run g = (opts (((List.range n).find? (f g)).getD d)).run g) := by
  refine ⟨by simp [EffI.run, pickC, hp], fun hf => by simp [EffI.run, pickC, hf]⟩

end CR.CovW2_W1b
