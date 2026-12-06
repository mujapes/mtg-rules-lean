/-!
# GAP 25 (113.12): ability grant vs quality — syntactic criterion from rulings
Ruling (Ruxa / Muraganda class): "Auras and Equipment that grant abilities use the words
'gains' or 'has' and list a keyword ability or an ability in quotation marks."
"No abilities" = no rules text, incl. abilities that work in other zones (cycling counts).
General rule: an effect clause grants iff (verb ∈ {gains, has}) ∧ (object is keyword ∨ quoted).
-/
namespace CR.GrantForm

inductive Verb | gains | has | other
inductive Obj | keyword | quoted | phrase   -- phrase: "can't be blocked", "+1/+1", ...

structure Clause where
  verb : Verb
  obj  : Obj

def grants : Clause → Bool
  | ⟨.gains, .keyword⟩ | ⟨.gains, .quoted⟩ | ⟨.has, .keyword⟩ | ⟨.has, .quoted⟩ => true
  | _ => false

/-- a creature has abilities iff its own text is nonempty or some applied clause grants -/
def hasAbilities (ownText : Nat) (applied : List Clause) : Bool :=
  ownText != 0 || applied.any grants

theorem phrase_is_quality (v : Verb) : grants ⟨v, .phrase⟩ = false := by cases v <;> rfl
theorem other_verb (o : Obj) : grants ⟨.other, o⟩ = false := by cases o <;> rfl
/-- "can't be blocked" from an Equipment keeps a vanilla creature ability-less -/
theorem vanilla_stays (v : Verb) : hasAbilities 0 [⟨v, .phrase⟩] = false := by
  cases v <;> rfl
theorem flying_counts : hasAbilities 0 [⟨.gains, .keyword⟩] = true := rfl

end CR.GrantForm
