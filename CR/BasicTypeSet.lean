/-!
# GAP 46 (305.7 vs 613): setting a land's basic type "loses copiable effects" inside layer 4
Engine decision (no direct ruling found): at layer 4, a basic-type-setting effect removes
(a) abilities from rules text — printed OR copied (copy effects supply text in layer 1),
(b) old land types; and adds the basic type's mana ability. Name/mana cost from layer 1 stay.
Granted abilities (other effects) stay (305.7 says so explicitly).
-/
namespace CR.BasicTypeSet

structure Land where
  name : String
  textAbils : List String     -- from printed or copied text
  grantedAbils : List String  -- from other effects
  landTypes : List String

def setBasic (l : Land) (t : String) : Land :=
  { l with textAbils := ["T: add mana of " ++ t], landTypes := [t] }

def vesuvaAsGlacial : Land := ⟨"Glacial Chasm", ["prevent all damage"], ["flying"], []⟩

theorem keeps_name : (setBasic vesuvaAsGlacial "Mountain").name = "Glacial Chasm" := rfl
theorem loses_copied_text :
    (setBasic vesuvaAsGlacial "Mountain").textAbils = ["T: add mana of Mountain"] := rfl
theorem keeps_granted : (setBasic vesuvaAsGlacial "Mountain").grantedAbils = ["flying"] := rfl

end CR.BasicTypeSet
