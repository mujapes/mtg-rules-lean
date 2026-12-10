import CR.Keywords
import CR.GameDuration

/-!
# 702.45 Bushido

Done by Codex (GAPS 305). A registered bushido instance matches the two
once-per-creature block events. Its resolution produces a timed layer-7c
modifier, addressed to the source's object ID (400.7, 613.4c).
The caller registers the trigger and adds the resolved modifier to its duration list.
-/
namespace CR.Bushido
open CR.Gm

def pat : GPat := fun o ev => match ev with
  | .blocksAny b => b == o.p.id
  | .becomesBlocked a => a == o.p.id
  | _ => false

def modifier (src stamp n : Nat) : DEff :=
  ⟨src, ⟨.ptMod, stamp, 0, 0, fun (p, t) => (p + n, t + n)⟩, .eot⟩

theorem on_block (o : GO) : pat o (.blocksAny o.p.id) = true := by simp [pat]
theorem on_blocked (o : GO) : pat o (.becomesBlocked o.p.id) = true := by simp [pat]
theorem pair_quiet (o : GO) (b a : Nat) : pat o (.blocks b a) = false := rfl

theorem other_quiet (o : GO) (i : Nat) (h : i ≠ o.p.id) :
    pat o (.blocksAny i) = false ∧ pat o (.becomesBlocked i) = false := by
  simp [pat, h]

theorem instances (k : Nat) : (kwPats (List.replicate k (.trig pat))).length = k :=
  kwPats_replicate pat k

theorem bonus (base : Nat → Int × Int) (src stamp n : Nat) :
    ptOf base (live [modifier src stamp n]) src = ((base src).1 + n, (base src).2 + n) := by
  simp [ptOf, live, modifier, CR.chars, CR.order]

theorem different_object (base : Nat → Int × Int) (src stamp n i : Nat) (h : src ≠ i) :
    ptOf base (live [modifier src stamp n]) i = base i := by
  simp [ptOf, live, modifier, h, CR.chars, CR.order]

/-- 514.2: the modifier drops out; other effects obey the normal duration rule. -/
theorem expires (ds : List DEff) (src stamp n : Nat) :
    endEot (ds ++ [modifier src stamp n]) = endEot ds := by
  simp [endEot, modifier, List.filter_append]

end CR.Bushido
