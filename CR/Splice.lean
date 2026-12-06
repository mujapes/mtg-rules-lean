/-!
# GAPS 171-172 (702.47a-e): splice = reveal card in hand while casting; the spell gains its
rules text (text only: not name, cost, types); "this spell" in spliced text = the host; the
revealed card STAYS in hand; each spliced card may be spliced only if every choice its text
needs (targets, modes) can be made now — checked before anything is committed.
-/
namespace CR.Splice

structure Card where
  id : Nat
  text : List String
  needs : List Nat        -- choice slots; each needs ≥1 legal option

structure Spell where
  name : String
  text : List String

def feasible (opts : Nat → Nat) (c : Card) : Bool := c.needs.all (opts · > 0)

/-- cast with splices: infeasible splices are rejected, hand unchanged -/
def castSplice (opts : Nat → Nat) (host : Spell) (sp : List Card) (hand : List Nat) :
    Option (Spell × List Nat) :=
  if sp.all (feasible opts) then some (⟨host.name, host.text ++ sp.flatMap (·.text)⟩, hand) else none

theorem splice_keeps_hand (o h sp hand s hd) (e : castSplice o h sp hand = some (s, hd)) : hd = hand := by
  unfold castSplice at e; split at e <;> simp_all

theorem splice_keeps_name (o h sp hand s hd) (e : castSplice o h sp hand = some (s, hd)) : s.name = h.name := by
  unfold castSplice at e; split at e <;> simp at e; rw [← e.1]

theorem splice_infeasible_rejected (o h sp hand) (c : Card) (hc : c ∈ sp) (hf : feasible o c = false) :
    castSplice o h sp hand = none := by
  unfold castSplice
  have : sp.all (feasible o) = false := by
    rw [List.all_eq_false]; exact ⟨c, hc, by simp [hf]⟩
  simp [this]

theorem splice_text_appended (o h sp hand s hd) (e : castSplice o h sp hand = some (s, hd)) :
    h.text <+: s.text := by
  unfold castSplice at e; split at e <;> simp at e; rw [← e.1]; exact ⟨_, rfl⟩

end CR.Splice
