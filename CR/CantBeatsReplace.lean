/-!
# GAP 30 (119.7 vs 119.8) + GAP 84 (614.17c vs 101.2): replacing an event that can't happen
General rule FROM THE CR (614.17c): "If an event can't happen, it can only be replaced by a
self-replacement effect (614.15). Other replacement and/or prevention effects can't modify or
replace it." So for life gain AND loss alike: forbidden event -> only self-replacements apply.
119.7's sentence is a special case; 119.8 needs no sentence. (Was OWN CALL; now CR-backed.)
-/
namespace CR.CantBeatsReplace

inductive Kind | gain | loss
  deriving DecidableEq

structure Ev where
  kind : Kind
  amt  : Nat

structure Repl where
  self : Bool             -- 614.15 self-replacement (part of the same spell/ability)
  f : Ev → Nat

def resolveEv (cant : List Kind) (r : Option Repl) (e : Ev) : Option Nat :=
  match r with
  | some r => if cant.contains e.kind && !r.self then none else some (r.f e)
  | none => if cant.contains e.kind then none else some e.amt

theorem other_repl_blocked (f : Ev → Nat) (k : Kind) (n : Nat) :
    resolveEv [k] (some ⟨false, f⟩) ⟨k, n⟩ = none := by cases k <;> rfl
theorem self_repl_applies (f : Ev → Nat) (k : Kind) (n : Nat) :
    resolveEv [k] (some ⟨true, f⟩) ⟨k, n⟩ = some (f ⟨k, n⟩) := by cases k <;> rfl
theorem plain_forbidden (k : Kind) (n : Nat) : resolveEv [k] none ⟨k, n⟩ = none := by cases k <;> rfl

end CR.CantBeatsReplace
