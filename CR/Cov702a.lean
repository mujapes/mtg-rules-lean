import CR.KwRecords9
import CR.Fuse
import CR.Ascend
import CR.Decayed
/-!
# 702 keyword sub-rules on the existing keyword models (overload, fuse, ascend, decayed)
(R89 audit: toy-model theorems removed, see GAPS 364)
-/
namespace CR.Cov702a
open CR.KwRecords9

/-- 702.96b: an overloaded text contains no "target" word, so the spell requires no targets -/
theorem overload_requires_no_targets (t : List Tok) : (overload t).count .target = 0 :=
  List.count_eq_zero.mpr (overload_no_target t)

/-- 702.96c: overload is a text-changing effect (612): word-for-word substitution, every word
other than "target" is unchanged and "target" becomes "each" -/
theorem overload_text_change (t : List Tok) (i : Nat) (h : i < t.length) :
    (overload t)[i]'(by simp [overload, h]) = (if t[i] = .target then .each else t[i]) := by
  simp [overload]

/-- 702.102b: a fused split spell has the combined characteristics of its halves:
total cost is the sum, targets are both halves' targets -/
theorem fused_combined (l r : CR.Fuse.Half) :
    CR.Fuse.fusedCost l r = l.cost + r.cost ∧ CR.Fuse.allTargets l r = l.targets ++ r.targets :=
  ⟨rfl, rfl⟩

/-- 702.102d: the fused spell's controller follows the left half, then the right half -/
theorem fused_left_then_right (legal : Nat → Bool) (l r : CR.Fuse.Half)
    (hl : l.targets = []) (hr : r.targets = []) :
    CR.Fuse.resolve legal l r = some (l.fx ++ r.fx) :=
  CR.Fuse.left_first legal l r (by simp [CR.Fuse.halfRuns, hl]) (by simp [CR.Fuse.halfRuns, hr])
    (Or.inl (by simp [CR.Fuse.allTargets, hl, hr]))

/-- 702.131a: ascend on an instant/sorcery: one check on resolution; ten or more permanents
gives the city's blessing, nine does not -/
theorem ascend_spell (b : Bool) : CR.Asc.check true 10 b = true ∧ CR.Asc.check true 9 false = false :=
  ⟨CR.Asc.ten_gets b, by simp [CR.Asc.check]⟩

/-- 702.131b: ascend on a permanent applies at any time and the blessing is kept for the game -/
theorem ascend_permanent (cs : List Nat) : CR.Asc.run true cs true = true := CR.Asc.run_monotone true cs

/-- 702.147a: decayed = can't block, and sacrificed at end of combat when it attacked -/
theorem decayed_means : CR.Dec.canBlock true = false ∧ CR.Dec.afterCombat true true = false :=
  ⟨rfl, rfl⟩

end CR.Cov702a
