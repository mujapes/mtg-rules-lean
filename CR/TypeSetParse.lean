/-!
# GAP 40 (205.1a): a type-setting effect replaces all card types EXCEPT instant/sorcery (literal)
# GAP 41 (205.3b/e): multi-word subtypes ("Time Lord") — parse against the CR list, longest match
-/
namespace CR.TypeSetParse

inductive CT | instant | sorcery | creature | artifact | land | enchantment
  deriving DecidableEq

def keep (t : CT) : Bool := t == .instant || t == .sorcery

def setTypes (old new : List CT) : List CT := old.filter keep ++ new

theorem sorcery_creature : setTypes [.sorcery] [.creature] = [.sorcery, .creature] := rfl
theorem artifact_replaced : setTypes [.artifact] [.creature] = [.creature] := rfl

/-- longest-match tokenizer over a known subtype list (words already split) -/
def parse (known : List (List String)) : List String → List (List String)
  | [] => []
  | w :: ws =>
    match ws with
    | w2 :: rest => if known.contains [w, w2] then [w, w2] :: parse known rest
                    else [w] :: parse known (w2 :: rest)
    | [] => [[w]]
termination_by l => l.length

def known : List (List String) := [["Time", "Lord"], ["Human"], ["Time"]]

theorem time_lord : parse known ["Time", "Lord", "Human"] = [["Time", "Lord"], ["Human"]] := by
  simp [parse, known]

end CR.TypeSetParse
