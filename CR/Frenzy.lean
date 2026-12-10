import CR.Bushido
import CR.GameValidStack

/-!
# 702.68 Frenzy

Done by Codex (GAPS 305). An explicit blocker declaration produces a single
unblocked event per unblocked attacker, including attackers put into combat.
Later block inputs do not emit that event again. The caller registers each Frenzy
instance and adds the resolved layer-7c modifier to its duration list.
The loop's implicit empty declaration on a pass is a separate path.
-/
namespace CR.Frenzy
open CR.Gm CR.GameValidStack

def pat : GPat := fun o ev => match ev with
  | .unblocked a => a == o.p.id
  | _ => false

def modifier (src stamp n : Nat) : DEff :=
  ⟨src, ⟨.ptMod, stamp, 0, 0, fun (p, t) => (p + n, t)⟩, .eot⟩

theorem declared_unblocked (pre post : CC) (a : Nat) :
    CR.Event.unblocked a ∈ unblockedEvs pre post ↔
      pre.blocksDeclared = false ∧ a ∈ post.atk ∧ ∀ p ∈ post.blk, p.2 ≠ a := by
  cases hd : pre.blocksDeclared <;> simp [unblockedEvs, hd, List.any_eq_false]

theorem no_retrigger (pre post : CC) (h : pre.blocksDeclared = true) :
    unblockedEvs pre post = [] := by simp [unblockedEvs, h]

theorem triggers_self (o : GO) : pat o (.unblocked o.p.id) = true := by simp [pat]
theorem attack_quiet (o : GO) (a : Nat) : pat o (.attacks a) = false := rfl

theorem bonus (base : Nat → Int × Int) (src stamp n : Nat) :
    ptOf base (live [modifier src stamp n]) src = ((base src).1 + n, (base src).2) := by
  simp [ptOf, live, modifier, CR.chars, CR.order]

theorem expires (ds : List DEff) (src stamp n : Nat) :
    endEot (ds ++ [modifier src stamp n]) = endEot ds := by
  simp [endEot, modifier, List.filter_append]

theorem instances (k : Nat) : (kwPats (List.replicate k (.trig pat))).length = k :=
  kwPats_replicate pat k

end CR.Frenzy
