/-!
# GAP 37 (201.4a): "choose a card name with characteristics X" is judged against Oracle text
The game state alone can't decide legality; the engine is parameterised by a card DB.
General rule: legalName db pred n ⇔ n ∈ db ∧ pred (db n). The same game with a different DB
can give a different answer, so the DB is part of the rules input, not of the state.
-/
namespace CR.NameDB

abbrev DB := String → Option Bool   -- name -> "has the asked characteristic" (none = no such card)

def legalName (db : DB) (n : String) : Bool := (db n).getD false

theorem unknown_illegal (db : DB) (n : String) (h : db n = none) : legalName db n = false := by
  simp [legalName, h]

/-- the DB really matters: two DBs, same name, different legality -/
theorem db_matters : ∃ d1 d2 : DB, legalName d1 "X" ≠ legalName d2 "X" :=
  ⟨fun _ => some true, fun _ => none, by decide⟩

end CR.NameDB
