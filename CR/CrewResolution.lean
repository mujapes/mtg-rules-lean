import CR.GameValidStackP6
import CR.IntervIfRes

/-! # 702.122e: the crew completion event names the creatures used -/

namespace CR.CrewResolution
open CR.Gm CR.GameValid CR.GameValidStack

/-- The receiving Vehicle, resolving stack entry's identity, and tapped members. -/
def crewCompletion : Event → Option (Nat × Nat × List Nat)
  | .ext tag (source :: _ :: uid :: members) =>
    if tag == crewResolutionEventTag then
      some (source.toNat, uid.toNat, members.map Int.toNat)
    else none
  | _ => none

def membersFor (vehicle : Nat) (event : Event) : Option (List Nat) :=
  (crewCompletion event).bind fun (source, _, members) =>
    if source == vehicle then some members else none

theorem crew_event_members (entry : Nat × Nat) (uid : Nat) (members : List Nat) :
    membersFor entry.1 (crewResolutionEvent entry uid members) = some members := by
  simp [membersFor, crewCompletion, crewResolutionEvent, List.map_map, Function.comp_def]

theorem no_crew_record_has_no_event (s : WG) (entry : Nat × Nat)
    (missing : recordedCrewMembers s entry = none) :
    crewResolutionEvents entry s = [] := by
  cases found : recordedCrew s entry <;> simp_all [recordedCrewMembers, crewResolutionEvents]

theorem crew_resolution_reports_tappers (s : WG) (entry : Nat × Nat) (uid : Nat) (members : List Nat)
    (paid : recordedCrew s entry = some (uid, members)) :
    (logResolution entry s).g.evs =
      s.g.evs ++ [crewResolutionEvent entry uid members, resolutionEvent entry] := by
  simp [logResolution, crewResolutionEvents, paid, List.append_assoc]

/-- Look up the record named by a specific crew-triggered ability, even after
another crew ability from the same Vehicle has resolved. -/
def crewRecord (g : Game) (uid : Nat) : Option (Nat × List Nat) :=
  (g.evs.filterMap crewCompletion).findSome? fun (vehicle, entryUID, members) =>
    if entryUID == uid then some (vehicle, members) else none

def crewRow (active : GV → GO → Bool) (condition : GV → Nat → List Nat → Bool)
    (view : GV) (event : Event) : List (Nat × Nat) := Id.run do
  let some (vehicle, uid, members) := crewCompletion event | return []
  let some source := view.objs.find? (·.p.id == vehicle) | return []
  if onBf source && active view source && condition view vehicle members then
    return [(source.p.ctrl, uid)]
  return []

theorem crew_row_fires (active : GV → GO → Bool) (condition : GV → Nat → List Nat → Bool)
    (v : GV) (entry : Nat × Nat) (uid : Nat) (members : List Nat) (source : GO)
    (found : v.objs.find? (·.p.id == entry.1) = some source)
    (onBattlefield : onBf source = true) (enabled : active v source = true)
    (satisfied : condition v entry.1 members = true) :
    crewRow active condition v (crewResolutionEvent entry uid members) = [(source.p.ctrl, uid)] := by
  simp [crewRow, crewCompletion, crewResolutionEvent, List.map_map, Function.comp_def,
    found, onBattlefield, enabled, satisfied]

def crewTriggerEffect (condition : GV → Nat → List Nat → Bool) (uid : Nat) (effect : EffI) : EffI :=
  CR.IntervIfRes.iifE
    (fun g => (crewRecord g uid).any fun (vehicle, members) => condition g.view vehicle members) effect

theorem crew_failed_if_skips_effect (condition : GV → Nat → List Nat → Bool) (uid : Nat)
    (effect : EffI) (g : Game) (vehicle : Nat) (members : List Nat)
    (found : crewRecord g uid = some (vehicle, members))
    (fails : condition g.view vehicle members = false) :
    (crewTriggerEffect condition uid effect).run g = g := by
  apply CR.IntervIfRes.false_nothing
  simp [found, fails]

/-- Install a becomes-crewed trigger. Its condition uses the event's tappers
when it triggers, then uses the same crew record on resolution. -/
def configureCrewTrigger (rules : Rules) (g : Game) (active : GV → GO → Bool)
    (condition : GV → Nat → List Nat → Bool) (effect : Nat → Nat → EffI) :
    Option (Rules × Game) :=
  let row := g.gT.length
  let resolve entry :=
    if isGT entry && ktJ entry == row then
      let uid := ktX entry
      crewTriggerEffect condition uid (effect (ktC entry) uid)
    else rules.eff entry
  if row < 64 && rules.table.n ≤ 64 then
    some ({ rules with eff := resolve }, { g with gT := g.gT ++ [crewRow active condition] })
  else none

end CR.CrewResolution
