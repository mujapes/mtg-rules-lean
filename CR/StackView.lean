import CR.GameValidStack

/-! # 405.4: spells and abilities as entries of the actual stack -/

namespace CR.StackView
open CR.Gm CR.GameValid CR.GameValidStack

/-- An ability entry has rules text and its own identity and controller.
It carries no spell characteristics, even while the source is in play. -/
inductive Entry where
  | spell (id controller owner : Nat) (profile : SB.Perm)
  | ability (uid : Option Nat) (source index : Nat) (text : String) (controller : Option Nat)

abbrev AbilityText := (Nat × Nat) → String
abbrev AbilityRecord := Nat × (Nat × Nat) × List Tgt

/-- Read a spell's public profile, including the nameless face-down
profile when the card underneath is hidden. -/
def spellEntry (g : Game) (id : Nat) : Option Entry :=
  (g.objs.find? (fun o => o.p.id == id && o.zone == .stack)).map fun o =>
    .spell id o.p.ctrl o.owner (spellCopyValues g o)

private def abilityEntry (s : WG) (text : AbilityText) (key : Nat × Nat)
    (record : Option AbilityRecord) : Entry :=
  let uid := record.map (·.1)
  .ability uid key.1 key.2 (text key) (uid.bind fun id => s.eControllers.lookup id)

private def readEntries (s : WG) (text : AbilityText) : List (Nat × Nat) → List AbilityRecord → List Entry
  | [], _ => []
  | key :: rest, records =>
    if isSpell key then
      (spellEntry s.g key.1).toList ++ readEntries s text rest records
    else
      let found := records.find? (·.2.1 == key)
      let later := match found with
        | some record => records.filter (·.1 != record.1)
        | none => records
      abilityEntry s text key found :: readEntries s text rest later

/-- Top to bottom. Consuming an ability record for each occurrence keeps
two copies of the same ability distinct, with their respective controllers. -/
def entries (s : WG) (text : AbilityText) : List Entry :=
  readEntries s text s.stack (syncE s.stack s.etg)

/-- Spell traits are properties of the spell object, never of an ability entry. -/
def Entry.spellProfile : Entry → Option SB.Perm
  | .spell _ _ _ profile => some profile
  | .ability .. => none

theorem ability_has_no_spell_characteristics (uid source index text controller) :
    (Entry.ability uid source index text controller).spellProfile = none := rfl

theorem spell_entry_uses_its_card (g : Game) (id : Nat) (o : GO)
    (found : g.objs.find? (fun o => o.p.id == id && o.zone == .stack) = some o) :
    spellEntry g id = some (.spell id o.p.ctrl o.owner (spellCopyValues g o)) := by
  simp [spellEntry, found]

theorem top_ability_uses_its_own_controller (s : WG) (text : AbilityText) (key : Nat × Nat)
    (rest : List (Nat × Nat)) (uid : Nat) (targets : List Tgt)
    (stack : s.stack = key :: rest) (ability : isSpell key = false)
    (record : (syncE s.stack s.etg).find? (·.2.1 == key) = some (uid, key, targets)) :
    (entries s text).head? = some (.ability (some uid) key.1 key.2 (text key) (s.eControllers.lookup uid)) := by
  unfold entries
  generalize syncE s.stack s.etg = records at record ⊢
  rw [stack]
  simp [readEntries, ability, record, abilityEntry]

end CR.StackView
