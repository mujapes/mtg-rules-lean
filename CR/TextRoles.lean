/-!
# GAP 76 (612.2): text change only hits words "used in the correct way" -> card text tokens carry
a role tag at load (color / type / name / other); a change "red -> blue" rewrites COLOR tokens only.
# GAP 77 (612.1): scope = rules text + type line, plus the named exceptions 612.6/7/8.
# GAP 78 (613.7a/c): equal timestamps -> order by position in card text (total order:
(timestamp, textIndex) lexicographic).
-/
namespace CR.TextRoles

inductive Role | color | type | name | other
  deriving DecidableEq

structure Tok where
  word : String
  role : Role

def changeColor (from_ to : String) (ts : List Tok) : List Tok :=
  ts.map (fun t => if t.role == .color && t.word == from_ then { t with word := to } else t)

/-- "Red Akroma" in a name stays; "red creature" (color) changes -/
theorem name_untouched :
    changeColor "red" "blue" [⟨"red", .name⟩, ⟨"red", .color⟩] = [⟨"red", .name⟩, ⟨"blue", .color⟩] := rfl

structure Eff where
  ts : Nat
  textIdx : Nat

def before (a b : Eff) : Bool := a.ts < b.ts || (a.ts == b.ts && a.textIdx < b.textIdx)

theorem tie_by_text : before ⟨5, 0⟩ ⟨5, 1⟩ = true ∧ before ⟨5, 1⟩ ⟨5, 0⟩ = false := ⟨rfl, rfl⟩

end CR.TextRoles
