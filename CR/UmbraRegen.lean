import CR.Replace
/-!
# GAP 200 (702.89a vs 701.19 regeneration): both are ordinary destruction replacements of the
same tier; 616.1's chooser picks. Instance of CR.replace, no special rule.
# GAP 208 (702.101a): extort reads the event that ACTUALLY happens = output of CR.replace.
-/
namespace CR.UmbraRegen

inductive Ev | destroy (id : Nat) | removeAura (id : Nat) | tapRemoveDmg (id : Nat)
  deriving DecidableEq

def umbra (c a : Nat) : Rep Ev := ⟨1, 4, (· == .destroy c), fun _ => some (.removeAura a)⟩
def regen (c : Nat) : Rep Ev := ⟨2, 4, (· == .destroy c), fun _ => some (.tapRemoveDmg c)⟩

theorem pick_umbra (c a : Nat) :
    (replace (fun _ _ => 0) [umbra c a, regen c] (.destroy c)).1 = some (.removeAura a) := by
  simp [replace, replaceF, cands, umbra, regen]

theorem pick_regen (c a : Nat) :
    (replace (fun _ _ => 1) [umbra c a, regen c] (.destroy c)).1 = some (.tapRemoveDmg c) := by
  simp [replace, replaceF, cands, umbra, regen]

end CR.UmbraRegen
